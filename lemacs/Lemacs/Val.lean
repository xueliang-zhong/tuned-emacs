/-!
# Values

A Lisp value is one natural number.  Even numbers are integers, odd numbers are
references into the heap.  Lean keeps a natural number below `2^63` in a register
without allocating, and with the encoding below those are exactly the integers
from `-2^61` to `2^61 - 1`: the fixnums of Emacs.  Larger integers are bignums, and
nothing else in the runtime has to know.

Every operation returns its result together with the proof that it is the right one.
-/

structure Val where
  bits : Nat
deriving DecidableEq, Inhabited, Repr

namespace Val

@[inline] def isInt (v : Val) : Bool := v.bits % 2 == 0
@[inline] def ref (i : Nat) : Val := ⟨2 * i + 1⟩
@[inline] def idx (v : Val) : Nat := v.bits / 2

@[inline] def ofNat (n : Nat) : Val := ⟨4 * n⟩
@[inline] def ofInt : Int → Val
  | .ofNat n => ⟨4 * n⟩
  | .negSucc n => ⟨4 * n + 2⟩

@[inline] def toInt (v : Val) : Int :=
  if v.bits % 4 == 0 then .ofNat (v.bits / 4) else .negSucc (v.bits / 4)

/-- The natural number held by `v`; 0 for a negative integer. -/
@[inline] def toNat (v : Val) : Nat := if v.bits % 4 == 0 then v.bits / 4 else 0

/-- `nil`, `t` and the mark of a variable without a value are the first three symbols. -/
@[inline] def nil : Val := ⟨1⟩
@[inline] def t : Val := ⟨3⟩
@[inline] def unbound : Val := ⟨5⟩
@[inline] def isNil (v : Val) : Bool := v.bits == 1
@[inline] def ofBool (b : Bool) : Val := if b then t else nil

@[simp] theorem isInt_ref (i) : (ref i).isInt = false := by simp [isInt, ref]
@[simp] theorem idx_ref (i) : (ref i).idx = i := by simp only [idx, ref]; omega
@[simp] theorem isInt_ofNat (n) : (ofNat n).isInt = true := by simp [isInt, ofNat]; omega
@[simp] theorem isInt_ofInt (n) : (ofInt n).isInt = true := by
  cases n <;> simp [isInt, ofInt] <;> omega
@[simp] theorem toInt_ofInt (n) : (ofInt n).toInt = n := by
  cases n with
  | ofNat n => simp [toInt, ofInt]
  | negSucc n =>
    have h : (4 * n + 2) % 4 = 2 := by omega
    have h' : (4 * n + 2) / 4 = n := by omega
    simp [toInt, ofInt, h, h']
theorem ofInt_toInt {v : Val} (h : v.isInt) : ofInt v.toInt = v := by
  obtain ⟨b⟩ := v
  simp only [isInt, beq_iff_eq] at h
  simp only [toInt, beq_iff_eq]
  split <;> simp only [ofInt, Val.mk.injEq] <;> omega

/-- `eq` on integers is equality of integers. -/
theorem eq_iff_toInt {a b : Val} (ha : a.isInt) (hb : b.isInt) : a = b ↔ a.toInt = b.toInt :=
  ⟨congrArg _, fun h => by rw [← ofInt_toInt ha, ← ofInt_toInt hb, h]⟩

/-- The integers Lean keeps unboxed are the fixnums of Emacs, no more and no fewer. -/
theorem fixnum_iff (n : Int) : (ofInt n).bits < 2 ^ 63 ↔ -2 ^ 61 ≤ n ∧ n < 2 ^ 61 := by
  cases n with
  | ofNat n => simp only [ofInt, Int.ofNat_eq_natCast]; omega
  | negSucc n => simp only [ofInt]; omega

theorem toInt_nonneg {v : Val} (h : v.bits % 4 = 0) : v.toInt = ((v.bits / 4 : Nat) : Int) := by
  simp [toInt, h]

/-- What an integer operation has to deliver. -/
abbrev IntIs (n : Int) := { r : Val // r.isInt ∧ r.toInt = n }

@[inline] def mkInt (n : Int) : IntIs n := ⟨ofInt n, by simp⟩

@[inline] def add (a b : Val) : IntIs (a.toInt + b.toInt) :=
  if h : a.bits % 4 = 0 ∧ b.bits % 4 = 0 then
    ⟨⟨a.bits + b.bits⟩, by
      have h3 : (a.bits + b.bits) % 4 = 0 := by omega
      rw [toInt_nonneg h.1, toInt_nonneg h.2, toInt_nonneg (v := ⟨_⟩) h3]
      simp only [isInt, beq_iff_eq]; omega⟩
  else mkInt _

@[inline] def sub (a b : Val) : IntIs (a.toInt - b.toInt) :=
  if h : a.bits % 4 = 0 ∧ b.bits % 4 = 0 ∧ b.bits ≤ a.bits then
    ⟨⟨a.bits - b.bits⟩, by
      have h3 : (a.bits - b.bits) % 4 = 0 := by omega
      rw [toInt_nonneg h.1, toInt_nonneg h.2.1, toInt_nonneg (v := ⟨_⟩) h3]
      simp only [isInt, beq_iff_eq]; omega⟩
  else mkInt _

@[inline] def mul (a b : Val) : IntIs (a.toInt * b.toInt) :=
  if h : a.bits % 4 = 0 ∧ b.bits % 4 = 0 then
    ⟨⟨a.bits * (b.bits / 4)⟩, by
      obtain ⟨⟨a⟩, ⟨b⟩⟩ := a, b
      simp only at h
      obtain ⟨x, rfl⟩ : ∃ x, a = 4 * x := ⟨a / 4, by omega⟩
      have h3 : (4 * x * (b / 4)) % 4 = 0 := by rw [Nat.mul_assoc]; omega
      rw [toInt_nonneg h.1, toInt_nonneg h.2, toInt_nonneg (v := ⟨_⟩) h3]
      have e : 4 * x * (b / 4) / 4 = x * (b / 4) := by rw [Nat.mul_assoc]; omega
      have e' : 4 * x / 4 = x := by omega
      simp only [isInt, beq_iff_eq, e, e']
      exact ⟨by omega, by simp⟩⟩
  else mkInt _

@[inline] def lt (a b : Val) : { r : Bool // r = decide (a.toInt < b.toInt) } :=
  if h : a.bits % 4 = 0 ∧ b.bits % 4 = 0 then
    ⟨decide (a.bits < b.bits), by
      rw [toInt_nonneg h.1, toInt_nonneg h.2, decide_eq_decide]; omega⟩
  else ⟨_, rfl⟩

end Val
