import Lean
import LeanElc.Semantics.Val
import gen.Opcodes

namespace LeanElc

/-- Encoded bytecode argument descriptor: bit 0–6 mandatory, bit 7 rest,
bit 8–14 total non-rest arguments. -/
structure ArgDesc where
  mandatory : Nat
  rest : Bool
  nonrest : Nat
deriving DecidableEq, Repr, Inhabited

namespace ArgDesc

def ofBits (n : Nat) : ArgDesc where
  mandatory := n &&& 0x7f
  rest := (n >>> 7) &&& 1 == 1
  nonrest := (n >>> 8) &&& 0x7f

def toBits (a : ArgDesc) : Nat :=
  (a.mandatory &&& 0x7f) ||| ((if a.rest then 1 else 0) <<< 7)
    ||| ((a.nonrest &&& 0x7f) <<< 8)

/-- Number of stack slots occupied by arguments, after padding missing
optional arguments and collecting `&rest` arguments into a list. -/
def stackSlots (a : ArgDesc) : Nat :=
  a.nonrest + (if a.rest then 1 else 0)

def accepts (a : ArgDesc) (nargs : Nat) : Bool :=
  a.mandatory ≤ nargs && (a.rest || nargs ≤ a.nonrest)

end ArgDesc

/-- A bytecode function body.  Constants are values; heap objects in the
constant vector are represented by `Val.ref`. -/
structure Code where
  args     : ArgDesc
  bytes    : ByteArray
  consts   : Array Val
  maxdepth : Nat

instance : Repr Code where
  reprPrec c prec :=
    let bytes := c.bytes.toList.map (fun b => repr b.toNat)
    Repr.addAppParen ("Code(args:=" ++ reprStr c.args ++ ", bytes:=" ++ toString bytes ++ ", consts:=" ++ reprStr c.consts ++ ", maxdepth:=" ++ toString c.maxdepth ++ ")") prec

/-- Reasons the model refuses to continue (`stuck`, as distinct from an
Emacs `signal`). -/
inductive StuckReason where
  | invalidOpcode (pc op : Nat)
  | truncatedInstruction (pc : Nat) (op : Nat)
  | endOfCode (pc : Nat)
  | invalidOperand (pc : Nat) (why : String)
  | stackUnderflow (pc : Nat) (need avail : Nat)
  | badConstant (pc idx : Nat)
  | badPointer (p : Ptr)
  | badObject (why : String)
  | badVarInstruction (pc : Nat) (idx : Nat)
  | unmodeledOpcode (pc op : Nat) (name : String)
  | unmodeledPrimitive (name : String)
  | primitiveStuck (why : StuckReason)
  | badFrame (why : String)
deriving Repr

/-- Decoded bytecode instruction.  Operands of family opcodes are expanded
into explicit fields. -/
inductive Instr where
  | stackRef (n : Nat)
  | stackSet (n : Nat)
  | discard
  | discardN (n : Nat) (preserveTos : Bool)
  | dup
  | constant (idx : Nat)
  | goto (target : Nat)
  | gotoIfNil (target : Nat)
  | gotoIfNotNil (target : Nat)
  | gotoIfNilElsePop (target : Nat)
  | gotoIfNotNilElsePop (target : Nat)
  | ret
  | call (nargs : Nat)
  | switch
  | car | cdr | cons | list1 | list2 | list3 | list4 | listN (n : Nat)
  | nth | nthcdr | eq | memq | isNot
  | consp | symbolp | listp | stringp | integerp | numberp
  | sub1 | add1 | numEq | gtr | lss | leq | geq | diff | negate | plus | max | min | mult
  | length | aref | aset | elt | substring
  | concat2 | concat3 | concat4 | concatN (n : Nat)
  | equal | assq | member | nreverse
  | stringEq | stringLt | carSafe | cdrSafe
  | setcar | setcdr | nconc
  | quo | rem
  | varref (idx : Nat) | varset (idx : Nat) | varbind (idx : Nat)
  | unbind (n : Nat)
  | pophandler | pushconditioncase (target : Nat) | pushcatch (target : Nat)
  | unwindProtect
  | symbolValue | symbolFunction | set | fset | get
  | raw (op : Nat) (name : String)
deriving Repr

namespace Code

def byte? (bs : ByteArray) (i : Nat) : Option Nat :=
  match bs.data[i]? with
  | some b => some b.toNat
  | none => none

def readU8 (bs : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match byte? bs i with
  | some b => some (b, i + 1)
  | none => none

/-- Two-byte operands are little endian, as produced by `byte-compile-lapcode`. -/
def readU16 (bs : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match byte? bs i, byte? bs (i + 1) with
  | some lo, some hi => some (lo + hi * 256, i + 2)
  | _, _ => none

def rawInstr? (op : Nat) : Option (Instr × String) :=
  match Gen.opcodeAt op with
  | some d => some (.raw op d.name, d.name)
  | none => none

/-- Decode the instruction at `pc`, returning the instruction and the next
program counter. -/
def decodeAt (c : Code) (pc : Nat) : Except StuckReason (Instr × Nat) :=
  if pc < c.bytes.size then
    let op := c.bytes.data[pc]!.toNat
    let next := pc + 1
    let u8 (f : Nat → Instr) : Except StuckReason (Instr × Nat) :=
      match readU8 c.bytes next with
      | some (v, npc) => .ok (f v, npc)
      | none => .error (.truncatedInstruction pc op)
    let u16 (f : Nat → Instr) : Except StuckReason (Instr × Nat) :=
      match readU16 c.bytes next with
      | some (v, npc) => .ok (f v, npc)
      | none => .error (.truncatedInstruction pc op)
    let one (i : Instr) : Except StuckReason (Instr × Nat) := .ok (i, next)
    let raw : Except StuckReason (Instr × Nat) :=
      match rawInstr? op with
      | some (i, _) => .ok (i, next)
      | none => .error (.invalidOpcode pc op)
    match op with
    | 0 => .error (.invalidOpcode pc op)
    | 1 | 2 | 3 | 4 | 5 => one (.stackRef op)
    | 6 => u8 .stackRef
    | 7 => u16 .stackRef
    | 8 | 9 | 10 | 11 | 12 | 13 => one (.varref (op - 8))
    | 14 => u8 .varref
    | 15 => u16 .varref
    | 16 | 17 | 18 | 19 | 20 | 21 => one (.varset (op - 16))
    | 22 => u8 .varset
    | 23 => u16 .varset
    | 24 | 25 | 26 | 27 | 28 | 29 => one (.varbind (op - 24))
    | 30 => u8 .varbind
    | 31 => u16 .varbind
    | 32 | 33 | 34 | 35 | 36 | 37 => one (.call (op - 32))
    | 38 => u8 .call
    | 39 => u16 .call
    | 40 | 41 | 42 | 43 | 44 | 45 => one (.unbind (op - 40))
    | 46 => u8 .unbind
    | 47 => u16 .unbind
    | 48 => one .pophandler
    | 49 => u16 .pushconditioncase
    | 50 => u16 .pushcatch
    | 56 => one .nth
    | 57 => one .symbolp
    | 58 => one .consp
    | 59 => one .stringp
    | 60 => one .listp
    | 61 => one .eq
    | 62 => one .memq
    | 63 => one .isNot
    | 64 => one .car
    | 65 => one .cdr
    | 66 => one .cons
    | 67 => one .list1
    | 68 => one .list2
    | 69 => one .list3
    | 70 => one .list4
    | 71 => one .length
    | 72 => one .aref
    | 73 => one .aset
    | 74 => one .symbolValue
    | 75 => one .symbolFunction
    | 76 => one .set
    | 77 => one .fset
    | 78 => one .get
    | 79 => one .substring
    | 80 => one .concat2
    | 81 => one .concat3
    | 82 => one .concat4
    | 83 => one .sub1
    | 84 => one .add1
    | 85 => one .numEq
    | 86 => one .gtr
    | 87 => one .lss
    | 88 => one .leq
    | 89 => one .geq
    | 90 => one .diff
    | 91 => one .negate
    | 92 => one .plus
    | 93 => one .max
    | 94 => one .min
    | 95 => one .mult
    | 129 => u16 .constant
    | 130 => u16 .goto
    | 131 => u16 .gotoIfNil
    | 132 => u16 .gotoIfNotNil
    | 133 => u16 .gotoIfNilElsePop
    | 134 => u16 .gotoIfNotNilElsePop
    | 135 => one .ret
    | 136 => one .discard
    | 137 => one .dup
    | 142 => one .unwindProtect
    | 152 => one .stringEq
    | 153 => one .stringLt
    | 154 => one .equal
    | 155 => one .nthcdr
    | 156 => one .elt
    | 157 => one .member
    | 158 => one .assq
    | 159 => one .nreverse
    | 160 => one .setcar
    | 161 => one .setcdr
    | 162 => one .carSafe
    | 163 => one .cdrSafe
    | 164 => one .nconc
    | 165 => one .quo
    | 166 => one .rem
    | 167 => one .numberp
    | 168 => one .integerp
    | 175 => u8 .listN
    | 176 => u8 .concatN
    | 177 => u8 (fun n => .raw 177 s!"byte-insertN:{n}")
    | 178 => u8 .stackSet
    | 179 => u16 .stackSet
    | 182 => u8 (fun b => .discardN (b &&& 0x7f) ((b &&& 0x80) != 0))
    | 183 => one .switch
    | n =>
      if n ≥ 192 && n ≤ 255 then one (.constant (n - 192))
      else raw
  else .error (.endOfCode pc)

end Code

end LeanElc
