import LeanElc.Semantics.Outcome
import LeanElc.Semantics.Unwind
import LeanElc.Prim.Registry

namespace LeanElc

namespace Frame

def push (f : Frame) (v : Val) : Frame :=
  { f with stack := f.stack.push v }

def pop? (f : Frame) : Option (Val × Frame) :=
  match f.stack.back? with
  | some v => some (v, { f with stack := f.stack.pop })
  | none => none

def ref? (f : Frame) (n : Nat) : Option Val :=
  if n < f.stack.size then
    some f.stack[f.stack.size - 1 - n]!
  else none

end Frame

namespace Step

def stuckOutcome (why : StuckReason) : StepResult := .finished (.stuck why)

def setHead (σ : State) (f' : Frame) : State :=
  match σ.frames with
  | _ :: rest => { σ with frames := f' :: rest }
  | [] => { σ with frames := [f'] }

def head? (σ : State) : Option Frame := σ.frames.head?

/-- Build a new state that begins unwinding a signal, allocating the error
data list on the heap. -/
def signalState (σ : State) (symName : String) (dataArgs : List Val) : StepResult :=
  let (symVal, σ1) := σ.ensureSymbol symName
  let (dataVal, σ2) := σ1.allocList dataArgs
  .running { σ2 with mode := .unwind (.signal symVal dataVal) }

def signalStateVal (σ : State) (sym data : Val) : StepResult :=
  .running { σ with mode := .unwind (.signal sym data) }

def throwState (σ : State) (tag v : Val) : StepResult :=
  .running { σ with mode := .unwind (.throw tag v) }

def applyPrimOutcome (_σ : State) : PrimOutcome → StepResult
  | .value v σ' =>
      match σ'.frames with
      | f :: rest => .running { σ' with frames := f.push v :: rest }
      | [] => stuckOutcome (.badFrame "primitive value without frame")
  | .signal sym data σ' =>
      .running { σ' with mode := .unwind (.signal sym data) }
  | .throw tag v σ' =>
      .running { σ' with mode := .unwind (.throw tag v) }
  | .stuck why => stuckOutcome why

/-- Effective code of a closure: captured values replace the leading dummy
constant cells. -/
def closureCode (code : Code) (captured : Array Val) : Code :=
  let tail := code.consts.toList.drop captured.size
  { code with consts := (captured.toList ++ tail).toArray }

/-- Compute the initial callee stack from a call argument list. -/
def calleeStack (σ : State) (code : Code) (args : List Val) : Array Val × State :=
  let fixed := code.args.nonrest
  let fixedVals : List Val :=
    (List.range fixed).map (fun i => (args[i]?).getD .nil)
  if code.args.rest then
    let restArgs := args.drop fixed
    let (restVal, σ1) := σ.allocList restArgs
    ((fixedVals ++ [restVal]).toArray, σ1)
  else
    (fixedVals.toArray, σ)

/-- Push a call frame.  For a cleanup frame, `pausedMode` is restored when
the frame returns and its result value is discarded. -/
def pushFrame (σ : State) (code : Code) (args : List Val)
    (cleanup : Bool := false) (pausedMode : ExecMode := .run) : StepResult :=
  if !code.args.accepts args.length then
    applyPrimOutcome σ (Prim.wrongNumberArgs σ .nil args.length)
  else
    let (stackArr, σ1) := calleeStack σ code args
    let newDepth := σ1.evalDepth + 1
    if newDepth > defaultMaxEvalDepth then
      applyPrimOutcome σ1 (Prim.makeSignal σ1 "excessive-lisp-nesting" [])
    else
      let frame : Frame :=
        { code := code, pc := 0, stack := stackArr
        , frameId := σ1.nextFrameId
        , specBase := σ1.specpdl.length
        , cleanup := cleanup
        , pausedMode := pausedMode }
      .running
        { σ1 with
          frames := frame :: σ1.frames
          evalDepth := newDepth
          nextFrameId := σ1.nextFrameId + 1
          mode := .run }

/-- Call a Lisp value with arguments. -/
def callValue (σ : State) (fnVal : Val) (args : List Val)
    (cleanup : Bool := false) (pausedMode : ExecMode := .run) : StepResult :=
  match fnVal with
  | .ref p =>
      match σ.heap[p]? with
      | some (.bcfn code) =>
          pushFrame σ code args cleanup pausedMode
      | some (.closure code captured) =>
          pushFrame σ (closureCode code captured) args cleanup pausedMode
      | some (.opaque tag) =>
          match tag with
          | "prim:make-closure" => applyPrimOutcome σ (Prim.primMakeClosure σ args)
          | _ => stuckOutcome (.unmodeledPrimitive tag)
      | some _ => applyPrimOutcome σ (Prim.invalidFunction σ fnVal)
      | none => stuckOutcome (.badPointer p)
  | .sym id =>
      match σ.syms.getFunctionCell? id with
      | some (some fv) =>
          match fv with
          | .ref p =>
              match σ.heap[p]? with
              | some (.bcfn code) => pushFrame σ code args cleanup pausedMode
              | some (.closure code captured) =>
                  pushFrame σ (closureCode code captured) args cleanup pausedMode
              | _ => applyPrimOutcome σ (Prim.invalidFunction σ fnVal)
          | _ => applyPrimOutcome σ (Prim.invalidFunction σ fnVal)
      | _ =>
          match σ.syms.name? id with
          | some name =>
              match lookupPrim name with
              | some entry =>
                  let tooFew := args.length < entry.minArgs
                  let tooMany := match entry.maxArgs with
                    | some m => args.length > m
                    | none => false
                  if tooFew || tooMany then
                    applyPrimOutcome σ (Prim.wrongNumberArgs σ fnVal args.length)
                  else
                    applyPrimOutcome σ (entry.impl σ args)
              | none => applyPrimOutcome σ (Prim.voidFunction σ fnVal)
          | none => stuckOutcome (.badObject "unknown symbol id")
  | _ => applyPrimOutcome σ (Prim.invalidFunction σ fnVal)

/-- Pop the top `n` values, returning them in bottom-to-top order. -/
def popN (f : Frame) (n : Nat) : Option (List Val × Frame) :=
  if n ≤ f.stack.size then
    let start := f.stack.size - n
    let vals := (f.stack.extract start f.stack.size).toList
    some (vals, { f with stack := f.stack.extract 0 start })
  else none

def pushVal (f : Frame) (v : Val) : Frame := f.push v

/-- Convert an array of stack values to a Lisp list value. -/
def allocValList (σ : State) (vals : List Val) : Val × State :=
  σ.allocList vals

/-- Find the frame with `frameId` in the frame stack, discarding all frames
above it. -/
def dropToFrame : List Frame → Nat → Option (Frame × List Frame)
  | [], _ => none
  | f :: rest, id =>
      if f.frameId == id then some (f, rest)
      else dropToFrame rest id

/-- Apply a handler transition inside the frame stack. -/
def jumpHandler (σ : State) (fid target depth : Nat) (value : Option Val)
    : StepResult :=
  match dropToFrame σ.frames fid with
  | none => stuckOutcome (.badFrame "handler frame vanished")
  | some (f, rest) =>
      if depth ≤ f.stack.size then
        let stack := f.stack.extract 0 depth
        let stack' := match value with
          | some v => stack.push v
          | none => stack
        let f' := { f with pc := target, stack := stack' }
        .running { σ with frames := f' :: rest, mode := .run }
      else
        stuckOutcome (.badFrame "handler stack depth exceeds current stack")

/-- One step of a pending `unbind n`. -/
def processUnbind (σ : State) (n : Nat) : StepResult :=
  if n == 0 then
    .running { σ with mode := .run }
  else
    match σ.frames with
    | [] => stuckOutcome (.badFrame "unbind without frame")
    | _ :: _ =>
        match σ.specpdl with
        | [] => stuckOutcome (.badFrame "unbind specpdl underflow")
        | e :: rest =>
            match e with
            | .bind sid old =>
                let σ1 := { σ with specpdl := rest, mode := .unbind (n - 1) }
                .running { σ1 with syms := σ1.syms.setValue sid old }
            | .unwind handler =>
                callValue { σ with specpdl := rest } handler [] true (.unbind (n - 1))
            | .catch _ _ _ _ => .running { σ with specpdl := rest, mode := .unbind (n - 1) }
            | .condition _ _ _ _ => .running { σ with specpdl := rest, mode := .unbind (n - 1) }

/-- One step of unwinding a non-local exit event. -/
def processUnwind (σ : State) (ev : ExitKind) : StepResult :=
  match σ.frames with
  | [] =>
      match ev with
      | .signal sym data => .finished (.signal sym data σ)
      | .throw tag v => .finished (.throw tag v σ)
  | f :: rest =>
      if σ.specpdl.length ≤ f.specBase then
        .running
          { σ with
            frames := rest
            evalDepth := σ.evalDepth - 1
            mode := .unwind ev }
      else
        match σ.specpdl with
        | [] => stuckOutcome (.badFrame "specpdl shorter than specBase")
        | e :: restSpec =>
            let σPop := { σ with specpdl := restSpec }
            match e with
            | .bind sid old =>
                let σ1 := { σPop with mode := .unwind ev }
                .running { σ1 with syms := σ1.syms.setValue sid old }
            | .unwind handler =>
                callValue σPop handler [] true (.unwind ev)
            | .catch tag target depth fid =>
                match ev with
                | .throw t v =>
                    if valEq tag t then
                      jumpHandler σPop fid target depth (some v)
                    else
                      .running { σPop with mode := .unwind ev }
                | .signal _ _ =>
                    .running { σPop with mode := .unwind ev }
            | .condition conds target depth fid =>
                match ev with
                | .signal sym data =>
                    if condListMatches σ conds sym then
                      let (p, h') := σPop.heap.alloc (.cons sym data)
                      let condVal := .ref p
                      jumpHandler { σPop with heap := h' } fid target depth (some condVal)
                    else
                      .running { σPop with mode := .unwind ev }
                | .throw _ _ =>
                    .running { σPop with mode := .unwind ev }

/-- Evaluate a binary primitive opcode. -/
def execPrim1 (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    : StepResult :=
  match popN f 1 with
  | none => stuckOutcome (.stackUnderflow f.code.bytes.size 1 f.stack.size)
  | some ([x], f') =>
      let σ1 := setHead σ f'
      applyPrimOutcome σ1 (prim σ1 [x])
  | some _ => stuckOutcome (.badFrame "execPrim1 arity")

def execPrim2 (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    : StepResult :=
  match popN f 2 with
  | none => stuckOutcome (.stackUnderflow f.code.bytes.size 2 f.stack.size)
  | some (vals, f') =>
      let σ1 := setHead σ f'
      applyPrimOutcome σ1 (prim σ1 vals)

def execPrim3 (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    : StepResult :=
  match popN f 3 with
  | none => stuckOutcome (.stackUnderflow f.code.bytes.size 3 f.stack.size)
  | some (vals, f') =>
      let σ1 := setHead σ f'
      applyPrimOutcome σ1 (prim σ1 vals)

def execPrimN (σ : State) (f : Frame) (n : Nat)
    (prim : State → List Val → PrimOutcome) : StepResult :=
  match popN f n with
  | none => stuckOutcome (.stackUnderflow f.code.bytes.size n f.stack.size)
  | some (vals, f') =>
      let σ1 := setHead σ f'
      applyPrimOutcome σ1 (prim σ1 vals)

/-- Execute one instruction in the head frame.  `f` already has its pc
advanced past the instruction. -/
def execInstr (σ : State) (pc : Nat) (f : Frame) : Instr → StepResult
  | .stackRef n =>
      match f.ref? n with
      | some v => .running (setHead σ (f.push v))
      | none => stuckOutcome (.stackUnderflow pc (n + 1) f.stack.size)
  | .stackSet n =>
      if n < f.stack.size then
        match f.stack.back? with
        | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
        | some v =>
            let idx := f.stack.size - 1 - n
            let s1 := f.stack.set! idx v
            .running (setHead σ { f with stack := s1.pop })
      else stuckOutcome (.stackUnderflow pc (n + 1) f.stack.size)
  | .discard =>
      match f.pop? with
      | some (_, f') => .running (setHead σ f')
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .discardN n preserveTos =>
      if preserveTos then
        if n + 1 ≤ f.stack.size then
          let tos := f.stack[f.stack.size - 1]!
          let pref := f.stack.extract 0 (f.stack.size - 1 - n)
          .running (setHead σ { f with stack := pref.push tos })
        else stuckOutcome (.stackUnderflow pc (n + 1) f.stack.size)
      else
        if n ≤ f.stack.size then
          .running (setHead σ { f with stack := f.stack.extract 0 (f.stack.size - n) })
        else stuckOutcome (.stackUnderflow pc n f.stack.size)
  | .dup =>
      match f.stack.back? with
      | some v => .running (setHead σ (f.push v))
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .constant idx =>
      if idx < f.code.consts.size then
        .running (setHead σ (f.push f.code.consts[idx]!))
      else stuckOutcome (.badConstant pc idx)
  | .goto target =>
      .running (setHead σ { f with pc := target })
  | .gotoIfNil target =>
      match f.pop? with
      | some (v, f') =>
          let f'' := if v.isNil then { f' with pc := target } else f'
          .running (setHead σ f'')
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .gotoIfNotNil target =>
      match f.pop? with
      | some (v, f') =>
          let f'' := if v.isTruthy then { f' with pc := target } else f'
          .running (setHead σ f'')
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .gotoIfNilElsePop target =>
      match f.stack.back? with
      | some v =>
          if v.isNil then .running (setHead σ { f with pc := target })
          else .running (setHead σ { f with stack := f.stack.pop })
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .gotoIfNotNilElsePop target =>
      match f.stack.back? with
      | some v =>
          if v.isTruthy then .running (setHead σ { f with pc := target })
          else .running (setHead σ { f with stack := f.stack.pop })
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
  | .ret =>
      match f.pop? with
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
      | some (v, _f') =>
          match σ.frames with
          | [] => stuckOutcome (.badFrame "return without frame")
          | _ :: rest =>
              if f.cleanup then
                .running
                  { σ with
                    frames := rest
                    evalDepth := σ.evalDepth - 1
                    mode := f.pausedMode }
              else
                match rest with
                | [] =>
                    .finished (.ret v
                      { σ with frames := [], evalDepth := σ.evalDepth - 1 })
                | caller :: rest2 =>
                    .running
                      { σ with
                        frames := caller.push v :: rest2
                        evalDepth := σ.evalDepth - 1 }
  | .call nargs =>
      match popN f (nargs + 1) with
      | none => stuckOutcome (.stackUnderflow pc (nargs + 1) f.stack.size)
      | some (vals, f') =>
          match vals with
          | fn :: actualArgs =>
              let σ1 := setHead σ f'
              match fn with
              | .sym id =>
                  match σ1.syms.getFunctionCell? id with
                  | some (some _) => callValue σ1 fn actualArgs
                  | _ =>
                      match σ1.syms.name? id with
                      | some "funcall" =>
                          match actualArgs with
                          | f :: as => callValue σ1 f as
                          | [] => applyPrimOutcome σ1
                              (Prim.wrongNumberArgs σ1 fn actualArgs.length)
                      | some "apply" =>
                          match actualArgs with
                          | f :: rest =>
                              match rest.getLast? with
                              | none => applyPrimOutcome σ1
                                  (Prim.wrongNumberArgs σ1 fn actualArgs.length)
                              | some last =>
                                  let pref := rest.dropLast
                                  match last with
                                  | .sym 0 => callValue σ1 f pref
                                  | .ref p =>
                                      match σ1.heap[p]? with
                                      | some (.cons _ _) =>
                                          match listElems? σ1.heap last with
                                          | some es => callValue σ1 f (pref ++ es)
                                          | none => applyPrimOutcome σ1
                                              (Prim.wrongType σ1 "listp" last)
                                      | _ => applyPrimOutcome σ1
                                          (Prim.wrongType σ1 "listp" last)
                                  | _ => applyPrimOutcome σ1
                                      (Prim.wrongType σ1 "listp" last)
                          | [] => applyPrimOutcome σ1
                              (Prim.wrongNumberArgs σ1 fn actualArgs.length)
                      | _ => callValue σ1 fn actualArgs
              | _ => callValue σ1 fn actualArgs
          | [] => stuckOutcome (.badFrame "empty call stack segment")
  | .switch =>
      match popN f 2 with
      | none => stuckOutcome (.stackUnderflow pc 2 f.stack.size)
      | some ([key, table], f') =>
          match table with
          | .ref p =>
              match σ.heap[p]? with
              | some (.hash test entries) =>
                  let keyEq := match test with
                    | .eq => valEq
                    | .eql => fun a b => match a, b with
                        | .int x, .int y => x == y
                        | .float x, .float y => x == y
                        | .sym x, .sym y => x == y
                        | .ref x, .ref y => x == y
                        | _, _ => false
                    | .equal => Prim.valEqual σ.heap 100000
                  match entries.find? (fun (k, _) => keyEq k key) with
                  | some (_, .int target) =>
                      if 0 ≤ target then
                        .running (setHead σ { f' with pc := target.toNat })
                      else stuckOutcome (.badObject "negative switch target")
                  | some _ => stuckOutcome (.badObject "switch target is not an integer")
                  | none => .running (setHead σ f')
              | _ => stuckOutcome (.badObject "switch table is not a hash table")
          | _ => stuckOutcome (.badObject "switch table is not a reference")
      | some _ => stuckOutcome (.badFrame "switch arity")
  | .listN n =>
      match popN f n with
      | none => stuckOutcome (.stackUnderflow pc n f.stack.size)
      | some (vals, f') =>
          let (listVal, σ') := allocValList σ vals
          .running (setHead σ' (f'.push listVal))
  | .list1 => execListOp σ pc f 1
  | .list2 => execListOp σ pc f 2
  | .list3 => execListOp σ pc f 3
  | .list4 => execListOp σ pc f 4
  | .car => execPrim1 σ f Prim.primCar
  | .cdr => execPrim1 σ f Prim.primCdr
  | .carSafe => execPrim1 σ f Prim.primCarSafe
  | .cdrSafe => execPrim1 σ f Prim.primCdrSafe
  | .cons => execPrim2 σ f Prim.primCons
  | .eq => execPrim2 σ f Prim.primEq
  | .memq => execPrim2 σ f Prim.primMemq
  | .member => execPrim2 σ f Prim.primMember
  | .assq => execPrim2 σ f Prim.primAssq
  | .equal => execPrim2 σ f Prim.primEqual
  | .nth => execPrim2 σ f Prim.primNth
  | .nthcdr => execPrim2 σ f Prim.primNthcdr
  | .isNot => execPrim1 σ f Prim.primNot
  | .consp => execPrim1 σ f Prim.primConsp
  | .symbolp => execPrim1 σ f Prim.primSymbolp
  | .listp => execPrim1 σ f Prim.primListp
  | .stringp => execPrim1 σ f Prim.primStringp
  | .integerp => execPrim1 σ f Prim.primIntegerp
  | .numberp => execPrim1 σ f Prim.primNumberp
  | .add1 => execPrim1 σ f Prim.primAdd1
  | .sub1 => execPrim1 σ f Prim.primSub1
  | .negate => execPrim1 σ f Prim.primNegate
  | .plus => execPrim2 σ f Prim.primPlus
  | .diff => execPrim2 σ f Prim.primDiff
  | .mult => execPrim2 σ f Prim.primMult
  | .quo => execPrim2 σ f Prim.primQuo
  | .rem => execPrim2 σ f Prim.primRem
  | .numEq => execPrim2 σ f Prim.primNumEq
  | .gtr => execPrim2 σ f Prim.primGt
  | .lss => execPrim2 σ f Prim.primLt
  | .leq => execPrim2 σ f Prim.primLe
  | .geq => execPrim2 σ f Prim.primGe
  | .max => execPrim2 σ f Prim.primMax
  | .min => execPrim2 σ f Prim.primMin
  | .length => execPrim1 σ f Prim.primLength
  | .aref => execPrim2 σ f Prim.primAref
  | .elt => execPrim2 σ f Prim.primElt
  | .aset => execPrim3 σ f Prim.primAset
  | .stringEq => execPrim2 σ f Prim.primStringEq
  | .stringLt => execPrim2 σ f Prim.primStringLt
  | .setcar => execPrim2 σ f Prim.primSetcar
  | .setcdr => execPrim2 σ f Prim.primSetcdr
  | .symbolValue => execPrim1 σ f Prim.primSymbolValue
  | .symbolFunction => execPrim1 σ f Prim.primSymbolFunction
  | .set => execPrim2 σ f Prim.primSet
  | .fset => execPrim2 σ f Prim.primFset
  | .get => execPrim2 σ f Prim.primGet
  | .nreverse => execPrim1 σ f Prim.primNreverse
  | .nconc => execPrim2 σ f Prim.primNconc
  | .concat2 => execPrimN σ f 2 Prim.primConcat
  | .concat3 => execPrimN σ f 3 Prim.primConcat
  | .concat4 => execPrimN σ f 4 Prim.primConcat
  | .concatN n => execPrimN σ f n Prim.primConcat
  | .substring => execPrimN σ f 3 Prim.primSubstring
  | .pophandler =>
      match σ.specpdl with
      | .catch _ _ _ _ :: rest | .condition _ _ _ _ :: rest =>
          .running { σ with specpdl := rest }
      | _ => stuckOutcome (.badFrame "pophandler without handler")
  | .pushcatch target =>
      match popN f 1 with
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
      | some ([tag], f') =>
          let entry := SpecEntry.catch tag target f'.stack.size f'.frameId
          let σ1 := setHead σ f'
          .running { σ1 with specpdl := entry :: σ1.specpdl }
      | some _ => stuckOutcome (.badFrame "pushcatch arity")
  | .pushconditioncase target =>
      match popN f 1 with
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
      | some ([conds], f') =>
          let entry := SpecEntry.condition conds target f'.stack.size f'.frameId
          let σ1 := setHead σ f'
          .running { σ1 with specpdl := entry :: σ1.specpdl }
      | some _ => stuckOutcome (.badFrame "pushconditioncase arity")
  | .unwindProtect =>
      match popN f 1 with
      | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
      | some ([handler], f') =>
          let entry := SpecEntry.unwind handler
          let σ1 := setHead σ f'
          .running { σ1 with specpdl := entry :: σ1.specpdl }
      | some _ => stuckOutcome (.badFrame "unwind-protect arity")
  | .varref idx =>
      if idx < f.code.consts.size then
        match f.code.consts[idx]! with
        | .sym sid =>
            match σ.syms.getValue? sid with
            | some (some v) => .running (setHead σ (f.push v))
            | some none =>
                signalState (setHead σ f) "void-variable" [.sym sid]
            | none => stuckOutcome (.badObject "getValue failed")
        | _ => stuckOutcome (.badVarInstruction pc idx)
      else stuckOutcome (.badConstant pc idx)
  | .varset idx =>
      if idx < f.code.consts.size then
        match f.code.consts[idx]! with
        | .sym sid =>
            match popN f 1 with
            | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
            | some ([v], f') =>
                let σ1 := setHead σ f'
                .running { σ1 with syms := σ1.syms.setValue sid (some v) }
            | some _ => stuckOutcome (.badFrame "varset arity")
        | _ => stuckOutcome (.badVarInstruction pc idx)
      else stuckOutcome (.badConstant pc idx)
  | .varbind idx =>
      if idx < f.code.consts.size then
        match f.code.consts[idx]! with
        | .sym sid =>
            match popN f 1 with
            | none => stuckOutcome (.stackUnderflow pc 1 f.stack.size)
            | some ([v], f') =>
                let old := σ.syms.getValue? sid
                let oldVal := match old with
                  | some x => x
                  | none => none
                let σ1 := setHead σ f'
                let σ2 := { σ1 with syms := σ1.syms.setValue sid (some v) }
                .running { σ2 with specpdl := .bind sid oldVal :: σ2.specpdl }
            | some _ => stuckOutcome (.badFrame "varbind arity")
        | _ => stuckOutcome (.badVarInstruction pc idx)
      else stuckOutcome (.badConstant pc idx)
  | .unbind n =>
      let σ1 := setHead σ f
      .running { σ1 with mode := .unbind n }
  | .raw op name => stuckOutcome (.unmodeledOpcode pc op name)

where
  execListOp (σ : State) (pc : Nat) (f : Frame) (n : Nat) : StepResult :=
    match popN f n with
    | none => stuckOutcome (.stackUnderflow pc n f.stack.size)
    | some (vals, f') =>
        let (listVal, σ') := allocValList σ vals
        .running (setHead σ' (f'.push listVal))

/-- One machine transition. -/
def step (σ : State) : StepResult :=
  match σ.mode with
  | .unbind n => processUnbind σ n
  | .unwind ev => processUnwind σ ev
  | .run =>
      match σ.frames with
      | [] => stuckOutcome (.badFrame "step with no frame")
      | f :: rest =>
          match f.code.decodeAt f.pc with
          | .error why => stuckOutcome why
          | .ok (instr, nextPc) =>
              let f1 := { f with pc := nextPc }
              let σ1 := { σ with frames := f1 :: rest }
              execInstr σ1 f.pc f1 instr

/-- Initial state for running a code object with arguments.  The initial
frame replaces any pre-existing frame stack, while heap/symbol table are
preserved. -/
def startState (σ : State) (code : Code) (args : List Val) : Except Outcome State :=
  if !code.args.accepts args.length then
    let (symVal, σ1) := σ.ensureSymbol "wrong-number-of-arguments"
    let (data, σ2) := σ1.allocList [.sym 1, .int (Int.ofNat args.length)]
    .error (.signal symVal data σ2)
  else
    let (stackArr, σ1) := calleeStack σ code args
    if σ1.evalDepth + 1 > defaultMaxEvalDepth then
      let (symVal, σ2) := σ1.ensureSymbol "excessive-lisp-nesting"
      .error (.signal symVal .nil σ2)
    else
      let frame : Frame :=
        { code := code, pc := 0, stack := stackArr
        , frameId := σ1.nextFrameId, specBase := σ1.specpdl.length }
      .ok { σ1 with
            frames := [frame]
            evalDepth := σ1.evalDepth + 1
            nextFrameId := σ1.nextFrameId + 1
            mode := .run }

end Step

end LeanElc
