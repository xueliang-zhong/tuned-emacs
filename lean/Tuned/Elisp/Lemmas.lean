import Tuned.Elisp.Attr
import Tuned.Elisp.Prim

/-
# Reasoning about Emacs Lisp

The lemmas below evaluate a primitive whose arguments have a known type.  They
are the simp set `elisp`, and so are the generated definitions that are not
recursive.  `simp [elisp]` therefore turns a statement about Lisp into one
about integers, strings and lists, and `elisp_auto` tries to finish that.
-/

namespace Tuned.Elisp

/-! ## Values -/

@[elisp] theorem truthy_int (i : Int) : truthy (.int i) = true := by
  simp [truthy]

@[elisp] theorem truthy_str (s : String) : truthy (.str s) = true := by
  simp [truthy]

@[elisp] theorem truthy_cons (x y : Val) : truthy (.cons x y) = true := by
  simp [truthy]

@[elisp] theorem truthy_sym (s : String) :
    truthy (.sym s) = decide (s ≠ "nil") := by
  simp [truthy]

@[elisp] theorem truthy_ofBool (b : Bool) : truthy (ofBool b) = b := by
  cases b <;> decide

@[elisp] theorem ofBool_eq_nil (b : Bool) : ofBool b = .nil ↔ b = false := by
  cases b <;> decide

@[elisp] theorem ofBool_true : ofBool true = .t := rfl

@[elisp] theorem ofBool_false : ofBool false = .nil := rfl

@[elisp] theorem ofList_nil : ofList [] = .nil := rfl

@[elisp] theorem ofList_cons (x : Val) (xs : List Val) :
    ofList (x :: xs) = .cons x (ofList xs) := rfl

@[elisp] theorem ofList_eq_nil (xs : List Val) : ofList xs = .nil ↔ xs = [] := by
  cases xs <;> simp [ofList]

/-! ## Outcomes -/

attribute [elisp] pure_bind bind_assoc

@[elisp] theorem wrong_bind {α β : Type} (p : String) (v : Val)
    (f : α → Res β) : (wrong p v >>= f) = wrong p v := rfl

@[elisp] theorem throw_bind {α β : Type} (e : Signal) (f : α → Res β) :
    ((throw e : Res α) >>= f) = throw e := rfl

/-- A conditional is pushed out of the way of what follows it. -/
@[elisp] theorem ite_bind {α β : Type} (c : Prop) [Decidable c]
    (x y : Res α) (f : α → Res β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

@[elisp] theorem holds_pure (v : Val) : Holds (pure v) ↔ truthy v = true := by
  constructor
  · rintro ⟨w, h, hw⟩
    cases h
    exact hw
  · exact fun h => ⟨v, rfl, h⟩

@[elisp] theorem holds_wrong (p : String) (v : Val) :
    Holds (wrong p v) ↔ False := by
  constructor
  · rintro ⟨w, h, _⟩
    cases h
  · exact False.elim

@[elisp] theorem holds_throw (e : Signal) : Holds (throw e) ↔ False := by
  constructor
  · rintro ⟨w, h, _⟩
    cases h
  · exact False.elim

@[elisp] theorem holds_ite (c : Prop) [Decidable c] (x y : Res Val) :
    Holds (if c then x else y) ↔ (c → Holds x) ∧ (¬ c → Holds y) := by
  split <;> simp [*]

@[elisp] theorem assumed_pure (v : Val) :
    Assumed (pure v) ↔ truthy v = true := by
  constructor
  · rintro (h | h)
    · exact (holds_pure v).mp h
    · cases h
  · exact fun h => .inl ((holds_pure v).mpr h)

@[elisp] theorem assumed_wrong (p : String) (v : Val) :
    Assumed (wrong p v) ↔ False := by
  constructor
  · rintro (h | h)
    · exact (holds_wrong p v).mp h
    · cases h
  · exact False.elim

@[elisp] theorem assumed_arith : Assumed (throw .arith) ↔ False := by
  constructor
  · rintro (h | h)
    · exact (holds_throw _).mp h
    · cases h
  · exact False.elim

@[elisp] theorem assumed_outOfRange (v : Val) :
    Assumed (throw (.outOfRange v)) ↔ False := by
  constructor
  · rintro (h | h)
    · exact (holds_throw _).mp h
    · cases h
  · exact False.elim

@[elisp] theorem assumed_outside : Assumed (throw .outside) ↔ True :=
  ⟨fun _ => trivial, fun _ => .inr rfl⟩

@[elisp] theorem assumed_ite (c : Prop) [Decidable c] (x y : Res Val) :
    Assumed (if c then x else y) ↔
      (c → Assumed x) ∧ (¬ c → Assumed y) := by
  split <;> simp [*]

/-! ## Primitives -/

namespace Prim

@[elisp] theorem toInt_int (i : Int) : toInt (.int i) = pure i := rfl

@[elisp] theorem toInteger_int (i : Int) : toInteger (.int i) = pure i := rfl

@[elisp] theorem car_cons (x y : Val) : car (.cons x y) = pure x := rfl

@[elisp] theorem cdr_cons (x y : Val) : cdr (.cons x y) = pure y := rfl

@[elisp] theorem car_nil : car .nil = pure .nil := rfl

@[elisp] theorem cdr_nil : cdr .nil = pure .nil := rfl

attribute [elisp] null not equal eq cons list add sub mul div min max
  addN mulN subN divN minN maxN fold quotient mod rem succ pred compare lt le gt ge numEq
  chain ltN leN gtN geN numEqN append length

/-! The tests of a type, on each kind of value. -/

@[elisp] theorem consp_int (i : Int) : consp (.int i) = pure .nil := rfl

@[elisp] theorem consp_sym (s : String) : consp (.sym s) = pure .nil := rfl

@[elisp] theorem consp_str (s : String) : consp (.str s) = pure .nil := rfl

@[elisp] theorem consp_cons (x y : Val) : consp (.cons x y) = pure .t := rfl

@[elisp] theorem atom_int (i : Int) : atom (.int i) = pure .t := rfl

@[elisp] theorem atom_sym (s : String) : atom (.sym s) = pure .t := rfl

@[elisp] theorem atom_str (s : String) : atom (.str s) = pure .t := rfl

@[elisp] theorem atom_cons (x y : Val) : atom (.cons x y) = pure .nil := rfl

@[elisp] theorem integerp_int (i : Int) : integerp (.int i) = pure .t := rfl

@[elisp] theorem integerp_sym (s : String) : integerp (.sym s) = pure .nil := rfl

@[elisp] theorem integerp_str (s : String) : integerp (.str s) = pure .nil := rfl

@[elisp] theorem integerp_cons (x y : Val) : integerp (.cons x y) = pure .nil := rfl

@[elisp] theorem stringp_int (i : Int) : stringp (.int i) = pure .nil := rfl

@[elisp] theorem stringp_sym (s : String) : stringp (.sym s) = pure .nil := rfl

@[elisp] theorem stringp_str (s : String) : stringp (.str s) = pure .t := rfl

@[elisp] theorem stringp_cons (x y : Val) : stringp (.cons x y) = pure .nil := rfl

@[elisp] theorem symbolp_int (i : Int) : symbolp (.int i) = pure .nil := rfl

@[elisp] theorem symbolp_sym (s : String) : symbolp (.sym s) = pure .t := rfl

@[elisp] theorem symbolp_str (s : String) : symbolp (.str s) = pure .nil := rfl

@[elisp] theorem symbolp_cons (x y : Val) : symbolp (.cons x y) = pure .nil := rfl

@[elisp] theorem listp_int (i : Int) : listp (.int i) = pure .nil := by
  simp [listp, null, ofBool]

@[elisp] theorem listp_sym (s : String) :
    listp (.sym s) = pure (ofBool (decide (s = "nil"))) := by
  simp [listp, null]

@[elisp] theorem listp_str (s : String) : listp (.str s) = pure .nil := by
  simp [listp, null, ofBool]

@[elisp] theorem listp_cons (x y : Val) : listp (.cons x y) = pure .t := rfl

@[elisp] theorem symbolp_ofBool (b : Bool) : symbolp (ofBool b) = pure .t := by
  cases b <;> rfl

@[elisp] theorem listp_ofList (xs : List Val) :
    listp (ofList xs) = pure .t := by
  cases xs <;> rfl

@[elisp] theorem consp_ofList (xs : List Val) :
    consp (ofList xs) = pure (ofBool (!xs.isEmpty)) := by
  cases xs <;> rfl

@[elisp] theorem atom_ofList (xs : List Val) :
    atom (ofList xs) = pure (ofBool xs.isEmpty) := by
  cases xs <;> rfl

/-! Lists. -/

/-- For a list with a known beginning, as in `(nth 2 (list a b c))`. -/
@[elisp] theorem nthcdr_cons (i : Int) (x y : Val) :
    nthcdr (.int i) (.cons x y)
      = nthcdrFrom (.cons x y) i.toNat (.cons x y) := rfl

@[elisp] theorem nth_cons (i : Int) (x y : Val) :
    nth (.int i) (.cons x y)
      = (do car (← nthcdrFrom (.cons x y) i.toNat (.cons x y))) := rfl

@[elisp] theorem nthcdrFrom_zero (whole v : Val) :
    nthcdrFrom whole 0 v = pure v := by
  cases v <;> rfl

@[elisp] theorem nthcdrFrom_succ_cons (whole x y : Val) (n : Nat) :
    nthcdrFrom whole (n + 1) (.cons x y) = nthcdrFrom whole n y := rfl

@[elisp] theorem elements_ofList (xs : List Val) :
    elements (ofList xs) = pure xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, elements, ih]

@[elisp] theorem sequence_ofList (xs : List Val) :
    sequence (ofList xs) = pure xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact elements_ofList (x :: xs)

@[elisp] theorem sequence_nil : sequence .nil = pure [] := rfl

@[elisp] theorem sequence_cons (x y : Val) :
    sequence (.cons x y) = elements (.cons x y) := rfl

@[elisp] theorem elements_nil : elements .nil = pure [] := rfl

@[elisp] theorem elements_cons (x y : Val) :
    elements (.cons x y) = (do pure (x :: (← elements y))) := rfl

@[elisp] theorem sequence_str (s : String) :
    sequence (.str s) = pure (characters s) := rfl

@[elisp] theorem prepend_ofList (xs ys : List Val) :
    prepend xs (ofList ys) = ofList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [prepend, ofList] using ih

@[elisp] theorem reverse_ofList (xs : List Val) :
    reverse (ofList xs) = pure (ofList xs.reverse) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
      show (do pure (ofList (← sequence (ofList (x :: xs))).reverse)) = _
      simp [sequence_ofList]

/-- Going down a proper list never signals. -/
theorem nthcdrFrom_ofList (whole : Val) (n : Nat) (xs : List Val) :
    nthcdrFrom whole n (ofList xs) = pure (ofList (xs.drop n)) := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x xs => simpa [ofList, nthcdrFrom] using ih xs

@[elisp] theorem nthcdr_ofList (i : Int) (xs : List Val) :
    nthcdr (.int i) (ofList xs) = pure (ofList (xs.drop i.toNat)) :=
  nthcdrFrom_ofList _ _ _

@[elisp] theorem car_ofList (xs : List Val) :
    car (ofList xs) = pure (xs.head?.getD .nil) := by
  cases xs <;> rfl

@[elisp] theorem cdr_ofList (xs : List Val) :
    cdr (ofList xs) = pure (ofList xs.tail) := by
  cases xs <;> rfl

@[elisp] theorem nth_ofList (i : Int) (xs : List Val) :
    nth (.int i) (ofList xs) = pure (xs[i.toNat]?.getD .nil) := by
  simp [nth, nthcdr_ofList, car_ofList]

/-! Strings. -/

attribute [elisp] cadr cddr concat texts stringEq stringEmpty

@[elisp] theorem carSafe_cons (x y : Val) : carSafe (.cons x y) = pure x := rfl

@[elisp] theorem cdrSafe_cons (x y : Val) : cdrSafe (.cons x y) = pure y := rfl

@[elisp] theorem carSafe_nil : carSafe .nil = pure .nil := rfl

@[elisp] theorem cdrSafe_nil : cdrSafe .nil = pure .nil := rfl

@[elisp] theorem carSafe_ofList (xs : List Val) :
    carSafe (ofList xs) = pure (xs.head?.getD .nil) := by
  cases xs <;> rfl

@[elisp] theorem toText_str (s : String) : toText (.str s) = pure s := rfl

@[elisp] theorem toText_nil : toText .nil = pure "" := rfl

@[elisp] theorem toStr_str (s : String) : toStr (.str s) = pure s := rfl

@[elisp] theorem toName_str (s : String) : toName (.str s) = pure s := rfl

@[elisp] theorem characters_length (s : String) :
    (characters s).length = s.toList.length := by
  simp [characters]

/-- On strings `string-prefix-p` is the prefix order; the comparison of the
lengths that comes first changes nothing. -/
@[elisp] theorem stringPrefix_str (a b : String) :
    stringPrefix (.str a) (.str b)
      = pure (ofBool (a.toList.isPrefixOf b.toList)) := by
  simp only [stringPrefix, sequence_str, pure_bind, characters_length, toStr]
  split
  · rename_i h
    have : a.toList.isPrefixOf b.toList = false := by
      rw [Bool.eq_false_iff]
      intro hp
      have := (List.isPrefixOf_iff_prefix.mp hp).length_le
      omega
    rw [this]; rfl
  · rfl

@[elisp] theorem stringSuffix_str (a b : String) :
    stringSuffix (.str a) (.str b)
      = pure (ofBool (a.toList.isSuffixOf b.toList)) := by
  simp only [stringSuffix, sequence_str, pure_bind, characters_length, toStr]
  split
  · rename_i h
    have : a.toList.isSuffixOf b.toList = false := by
      rw [Bool.eq_false_iff]
      intro hp
      have := (List.isSuffixOf_iff_suffix.mp hp).length_le
      omega
    rw [this]; rfl
  · rfl

theorem isPlace_of_le (size : Nat) (i : Int) (h : i.natAbs ≤ size) :
    isPlace size i = true := by
  simp [isPlace, h]

/-- A piece of a string between two places in order. -/
theorem substring_str (s : String) (i j : Int) (h0 : 0 ≤ i) (h1 : i ≤ j)
    (h2 : j ≤ s.toList.length) :
    substring (.str s) (.int i) (.int j)
      = pure (.str (String.ofList ((s.toList.take j.toNat).drop i.toNat))) := by
  have hi := isPlace_of_le s.toList.length i (by omega)
  have hj := isPlace_of_le s.toList.length j (by omega)
  have ni : ¬ i < 0 := by omega
  have nj : ¬ j < 0 := by omega
  simp only [substring, bound, hi, hj, ni, nj, ite_true, ite_false, pure_bind]
  rw [ite_eq_left ⟨h0, h1, h2⟩]

/-- The rest of a string from a place in it. -/
theorem substring_str_nil (s : String) (i : Int) (h0 : 0 ≤ i)
    (h1 : i ≤ s.toList.length) :
    substring (.str s) (.int i) .nil
      = pure (.str (String.ofList (s.toList.drop i.toNat))) := by
  have hi := isPlace_of_le s.toList.length i (by omega)
  have ni : ¬ i < 0 := by omega
  simp only [substring, bound, hi, ni, ite_true, ite_false, pure_bind]
  rw [ite_eq_left ⟨h0, h1, Int.le_refl _⟩]
  simp

/-- A character of a string. -/
theorem aref_str (s : String) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < s.toList.length) :
    aref (.str s) (.int i)
      = pure (.int (s.toList[i.toNat]?.getD ' ').toNat) := by
  have hi := isPlace_of_le s.toList.length i (by omega)
  simp only [aref, hi, ite_true]
  rw [ite_eq_left ⟨h0, h1⟩]

/-- `member` finds an element of a proper list, and says so by not being
`nil`. -/
theorem member_ofList (x : Val) (xs : List Val) :
    ∃ v, member x (ofList xs) = pure v ∧ truthy v = decide (x ∈ xs) := by
  suffices h : ∀ whole, ∃ v, memberFrom whole x (ofList xs) = pure v ∧
      truthy v = decide (x ∈ xs) from h _
  intro whole
  induction xs with
  | nil => exact ⟨.nil, rfl, by simp [truthy]⟩
  | cons y ys ih =>
      by_cases h : x = y
      · exact ⟨.cons y (ofList ys), by simp [ofList, memberFrom, h],
          by simp [truthy_cons, h]⟩
      · obtain ⟨v, hv, ht⟩ := ih
        exact ⟨v, by simp [ofList, memberFrom, h, hv], by simp [ht, h]⟩

/-! Functions that take a function.  When the function returns `g x` for each
element `x`, these are the functions of Lean's library on `g`. -/

attribute [elisp] mapcar seqFilter seqFind seqSome

@[elisp] theorem mapped_nil (f : Val → Res Val) : mapped f [] = pure [] := rfl

@[elisp] theorem filtered_nil (f : Val → Res Val) :
    filtered f [] = pure [] := rfl

@[elisp] theorem found_nil (f : Val → Res Val) : found f [] = pure .nil := rfl

@[elisp] theorem someOf_nil (f : Val → Res Val) :
    someOf f [] = pure .nil := rfl

theorem mapped_eq (f : Val → Res Val) (g : Val → Val) (xs : List Val)
    (h : ∀ x ∈ xs, f x = pure (g x)) :
    mapped f xs = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [mapped, h x (by simp), pure_bind,
        ih fun y hy => h y (by simp [hy]), List.map_cons]

theorem filtered_eq (f : Val → Res Val) (g : Val → Bool) (xs : List Val)
    (h : ∀ x ∈ xs, ∃ y, f x = pure y ∧ truthy y = g x) :
    filtered f xs = pure (xs.filter g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨y, hy, ht⟩ := h x (by simp)
      simp only [filtered, hy, pure_bind,
        ih fun z hz => h z (by simp [hz]), List.filter_cons, ht]

theorem found_eq (f : Val → Res Val) (g : Val → Bool) (xs : List Val)
    (h : ∀ x ∈ xs, ∃ y, f x = pure y ∧ truthy y = g x) :
    found f xs = pure ((xs.find? g).getD .nil) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨y, hy, ht⟩ := h x (by simp)
      simp only [found, hy, pure_bind, ih fun z hz => h z (by simp [hz]), ht,
        List.find?_cons]
      cases g x <;> simp

end Prim

/-- Prove a generated statement that is linear arithmetic, or simpler, once
its Lisp is evaluated.  When that fails, the evaluated statement is the goal
that is left. -/
macro "elisp_auto" : tactic =>
  `(tactic| (simp [elisp, -bind_pure_comp] <;> first
      | (intros; omega)
      | grind
      | skip))

end Tuned.Elisp
