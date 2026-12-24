import Lemacs.Api
import Lemacs.Symbols
/-!
# Primitives the compiler knows

A verified primitive returns its result in a subtype that says what the result is.  The body
of the function is the proof: there is no way to write down a `car` that is not `car`.
-/

open Heap

inductive Num | i (n : Int) | f (x : Float)

namespace Num
def toFloat : Num → Float | i n => .ofInt n | f x => x
def tree : Num → Tree | i n => .int n | f x => .flo x
end Num

namespace Heap
/-- The position a marker holds, plus one. -/
def markerPos (h : Heap) (v : Val) : Option Nat :=
  match h.get v with
  | .marker b s => match h.get b with
    | .buf b _ => (b.marks[s]?).map (· / 2 + 1)
    | _ => none
  | _ => none

/-- The error for a value that is neither a number nor a marker with a position. -/
def notNumber (h : Heap) (type : String) (v : Val) : Err :=
  match h.get v with
  | .marker .. => ⟨"error", [.str "Marker does not point anywhere"]⟩
  | _ => .wrongType type v

def num (h : Heap) (v : Val) : Except Err Num :=
  if v.isInt then .ok (.i v.toInt) else
  match h.get v with
  | .flo x => .ok (.f x)
  | _ => match h.markerPos v with
    | some p => .ok (.i p)
    | none => .error (h.notNumber "number-or-marker-p" v)

def isSym (h : Heap) (v : Val) : Bool := match h.get v with | .sym .. => true | _ => false
def isCons (h : Heap) (v : Val) : Bool := match h.get v with | .cons .. => true | _ => false
def isVec (h : Heap) (v : Val) : Bool := match h.get v with | .vec _ => true | _ => false
def isStr (h : Heap) (v : Val) : Bool := match h.get v with | .str .. => true | _ => false
def name (h : Heap) (v : Val) : String := match h.get v with | .sym n .. => n | _ => ""
end Heap

namespace Prim
variable (h : Heap)

@[inline] def asCons : Obj → Option (Val × Val) | .cons a d => some (a, d) | _ => none
theorem asCons_iff {o a d} : asCons o = some (a, d) ↔ o = .cons a d := by cases o <;> simp [asCons]

/-- What `car` and `cdr` owe: the chosen half of a cons, and `nil` for `nil`. -/
structure Half (v : Val) (pick : Val → Val → Val) (o : Out h) : Prop where
  cons : ∀ a d, h.get v = .cons a d → ∃ s, o = .val (pick a d) s
  nil : v = .nil → (∀ a d, h.get v ≠ .cons a d) → ∃ s, o = .val .nil s

@[inline] def car (v : Val) (hv : h.Safe v) : { o : Out h // Half h v (fun a _ => a) o } :=
  match e : asCons (h.get v) with
  | some (a, d) => ⟨.val a (child_safe hv (asCons_iff.1 e) (.inl rfl)),
      ⟨fun a' d' k => by rw [k] at e; cases e; exact ⟨_, rfl⟩, fun _ n => absurd (asCons_iff.1 e) (n a d)⟩⟩
  | none => if n : v = .nil then ⟨.val .nil h.safe_nil, ⟨fun a d k => (by rw [k] at e; cases e), fun _ _ => ⟨_, rfl⟩⟩⟩
    else ⟨(Err.wrongType "listp" v).raise, ⟨fun a d k => (by rw [k] at e; cases e), fun k => absurd k n⟩⟩

@[inline] def cdr (v : Val) (hv : h.Safe v) : { o : Out h // Half h v (fun _ d => d) o } :=
  match e : asCons (h.get v) with
  | some (a, d) => ⟨.val d (child_safe hv (asCons_iff.1 e) (.inr rfl)),
      ⟨fun a' d' k => by rw [k] at e; cases e; exact ⟨_, rfl⟩, fun _ n => absurd (asCons_iff.1 e) (n a d)⟩⟩
  | none => if n : v = .nil then ⟨.val .nil h.safe_nil, ⟨fun a d k => (by rw [k] at e; cases e), fun _ _ => ⟨_, rfl⟩⟩⟩
    else ⟨(Err.wrongType "listp" v).raise, ⟨fun a d k => (by rw [k] at e; cases e), fun k => absurd k n⟩⟩

@[inline] def cons (a d : Val) (ha : h.Safe a) (hd : h.Safe d) : h.New fun h' v => h'.get v = .cons a d :=
  h.mk (.cons a d) (by rintro c (rfl | rfl); exacts [ha, hd]) rfl

def setCarF (v : Val) : Obj → Obj | .cons _ d => .cons v d | o => o
def setCdrF (v : Val) : Obj → Obj | .cons a _ => .cons a v | o => o
theorem setCarF_ok (v) : HD.Changes (setCarF v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setCarF, Obj.child] <;> grind⟩
theorem setCdrF_ok (v) : HD.Changes (setCdrF v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [setCdrF, Obj.child] <;> grind⟩

def setcar (r v : Val) (hv : h.Safe v) : Out h :=
  if h.isCons r then .ok (h.write r (setCarF v) v v (setCarF_ok v) hv hv) v (write_le h r _ v v _ hv hv) (write_le h r _ v v _ hv hv _ hv)
  else (Err.wrongType "consp" r).raise
def setcdr (r v : Val) (hv : h.Safe v) : Out h :=
  if h.isCons r then .ok (h.write r (setCdrF v) v v (setCdrF_ok v) hv hv) v (write_le h r _ v v _ hv hv) (write_le h r _ v v _ hv hv _ hv)
  else (Err.wrongType "consp" r).raise

/-- Walk `n` cells; the loop only ever holds safe values. -/
def nthcdr : Nat → (v : Val) → h.Safe v → Out h
  | 0, v, s => .val v s
  | n + 1, v, s => match e : h.get v with
    | .cons _ d => nthcdr n d (child_safe s e (.inr rfl))
    | _ => if v = .nil then .val .nil h.safe_nil else (Err.wrongType "listp" v).raise

def nth (n : Nat) (v : Val) (s : h.Safe v) : Out h :=
  match nthcdr h n v s with
  | .ok h' v le s => (car h' v s).1.after le
  | e => e

/-- `memq` with any test; the cell found, or `nil`. -/
def member (p : Val → Bool) : Nat → (v : Val) → h.Safe v → Out h
  | 0, _, _ => (Err.mk "circular-list" []).raise
  | n + 1, v, s => match e : h.get v with
    | .cons a d => if p a then .val v s else member p n d (child_safe s e (.inr rfl))
    | _ => if v = .nil then .val .nil h.safe_nil else (Err.wrongType "listp" v).raise

/-- `assq` with any test; elements that are not conses are skipped. -/
def assoc (p : Val → Bool) : Nat → (v : Val) → h.Safe v → Out h
  | 0, _, _ => (Err.mk "circular-list" []).raise
  | n + 1, v, s => match e : h.get v with
    | .cons a d =>
      if (match h.get a with | .cons k _ => p k | _ => false) then .val a (child_safe s e (.inl rfl))
      else assoc p n d (child_safe s e (.inr rfl))
    | _ => if v = .nil then .val .nil h.safe_nil else (Err.wrongType "listp" v).raise

/-- Whether a record is a char-table: `[char-table STARTS VALUES DEFAULT PARENT EXTRAS PURPOSE]`,
where the range that begins with `STARTS[i]` has the value `VALUES[i]`. -/
def isCharTable (a : Array Val) : Bool :=
  a.size == 7 && (match h.get (a.getD 0 .nil) with | .sym n _ _ _ _ => n == "char-table" | _ => false)

/-- The last range that begins at `c` or before, by halving. -/
def rangeOf (starts : Array Val) (c : Nat) : (fuel lo hi : Nat) → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
    let m := (lo + hi) / 2
    if (starts.getD m .nil).toNat ≤ c then rangeOf starts c f m hi else rangeOf starts c f lo m

def charTableGet (c : Nat) : (fuel : Nat) → Array Val → Val
  | 0, _ => .nil
  | f + 1, a =>
    let v := match h.get (a.getD 1 .nil), h.get (a.getD 2 .nil) with
      | .vec st, .vec vs => vs.getD (rangeOf st c 64 0 st.size) .nil
      | _, _ => .nil
    let v := if v.isNil then a.getD 3 .nil else v
    if !v.isNil then v else match h.get (a.getD 4 .nil) with
      | .record p => charTableGet c f p
      | _ => .nil

def aref (v i : Val) (s : h.Safe v) : Out h :=
  if !i.isInt then (Err.wrongType "integerp" i).raise else
  let bad (_ : Unit) : Out h := (Err.range [.v v, .v i]).raise
  if i.bits % 4 ≠ 0 then (match h.get v with | .record a => if isCharTable h a then (Err.wrongType "characterp" i).raise else bad () | _ => bad ()) else
  let n := i.bits / 4
  match e : h.get v with
  | .vec a => if hi : n < a.size then .val a[n] (child_safe s e (Array.getElem_mem hi)) else bad ()
  | .record a =>
    if isCharTable h a then .ofAfter (h.build (.v (charTableGet h n 100 a))) else
    if hi : n < a.size then .val a[n] (child_safe s e (Array.getElem_mem hi)) else bad ()
  | .str a _ => if hi : n < a.size then .int a[n] else bad ()
  | .clos c caps => match h.parts c caps with
    | some l => if hi : n < l.length then .ofAfter (h.build l[n]) else bad ()
    | none => bad ()
  | _ => (Err.wrongType "arrayp" v).raise

def elt (v i : Val) (s : h.Safe v) : Out h :=
  if h.isCons v || v == .nil then
    if !i.isInt then (Err.wrongType "integerp" i).raise else
    match nthcdr h i.toNat v s with
    | .ok h' w le s => if h'.isCons w then (car h' w s).1.after le else (Err.range [.v v, .v i]).raise
    | e => e
  else aref h v i s

def arith (io : Int → Int → Int) (fo : Float → Float → Float) (a b : Val) : Res :=
  if a.isInt && b.isInt then .ok (.int (io a.toInt b.toInt)) else do
  match ← h.num a, ← h.num b with
  | .i x, .i y => .ok (.int (io x y))
  | x, y => .ok (.flo (fo x.toFloat y.toFloat))

def cmpInt (o : Op2) (a b : Int) : Bool :=
  match o with | .lt => a < b | .le => a ≤ b | .gt => a > b | .ge => a ≥ b | _ => a == b
def cmpFloat (o : Op2) (a b : Float) : Bool :=
  match o with | .lt => a < b | .le => a ≤ b | .gt => a > b | .ge => a ≥ b | _ => a == b
def compare (o : Op2) (a b : Val) : Res :=
  if a.isInt && b.isInt then .ok (.v (.ofBool (cmpInt o a.toInt b.toInt))) else do
  match ← h.num a, ← h.num b with
  | .i x, .i y => .ok (.v (.ofBool (cmpInt o x y)))
  | x, y => .ok (.v (.ofBool (cmpFloat o x.toFloat y.toFloat)))

def op1 (o : Op1) (a : Val) (ha : h.Safe a) : Out h :=
  match o with
  | .car => car h a ha
  | .cdr => cdr h a ha
  | .carSafe => if h.isCons a then car h a ha else .val .nil h.safe_nil
  | .cdrSafe => if h.isCons a then cdr h a ha else .val .nil h.safe_nil
  | .not => .bool a.isNil
  | .consp => .bool (h.isCons a)
  | .listp => .bool (a.isNil || h.isCons a)
  | .symbolp => .bool (h.isSym a)
  | .stringp => .bool (h.isStr a)
  | .integerp => .bool a.isInt
  | .add1 => (arith h (· + ·) (· + ·) a (.ofNat 1)).out
  | .sub1 => (arith h (· - ·) (· - ·) a (.ofNat 1)).out

def op2 (o : Op2) (a b : Val) (ha : h.Safe a) (hb : h.Safe b) : Out h :=
  match o with
  | .cons => .ofNew (cons h a b ha hb)
  | .eq => .bool (a == b)
  | .add => (arith h (· + ·) (· + ·) a b).out
  | .sub => (arith h (· - ·) (· - ·) a b).out
  | .mul => (arith h (· * ·) (· * ·) a b).out
  | .setcar => setcar h a b hb
  | .setcdr => setcdr h a b hb
  | .nth => if a.isInt then nth h a.toNat b hb else (Err.wrongType "integerp" a).raise
  | .nthcdr => if a.isInt then nthcdr h a.toNat b hb else (Err.wrongType "integerp" a).raise
  | .memq => member h (· == a) (h.1.objs.size + 1) b hb
  | .assq => assoc h (· == a) (h.1.objs.size + 1) b hb
  | .aref => aref h a b ha
  | .elt => elt h a b ha
  | o => (compare h o a b).out

end Prim
