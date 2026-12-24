/-
# `tuned-async-evaluate--fits-p` and `tuned-async-evaluate--choose-program`

A form for a child Emacs may run in a smaller program instead.  Whether it
may is decided from the symbols in it, wherever they stand: a function can be
called through a quoted name too, as in `(funcall 'delete-file f)`.  A symbol
that Emacs knows, as a function or a special variable, has to be on a list of
names whose behaviour is compared; an unknown one is a local variable or a
tag.  What the reader of the other program might not understand is refused.

The search has a budget, so it ends on a circular form, and refuses it.
-/

namespace Tuned.AsyncProgram

/-- What the choice asks about a symbol. -/
structure Sym where
  /-- Read back, the printed name gives this very symbol. -/
  interned : Bool
  /-- `nil`, `t` or a keyword. -/
  constant : Bool
  allowed : Bool
  /-- A function or a special variable of this Emacs. -/
  known : Bool
  /-- The name starts with `%`, as the inner functions of the program do. -/
  inner : Bool
deriving DecidableEq, Repr

def symOk (s : Sym) : Bool :=
  s.interned && (s.constant || s.allowed || (!s.known && !s.inner))

/-- A Lisp form.  `data` is a number or a plain string, `other` anything unprintable. -/
inductive Form
  | data
  | other
  | sym (s : Sym)
  | cons (car cdr : Form)
  | vec (elements : List Form)

/-- Take one form off the stack, and put its parts on it. -/
def scan : Nat → List Form → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, .data :: st => scan n st
  | _ + 1, .other :: _ => false
  | n + 1, .sym s :: st => symOk s && scan n st
  | n + 1, .cons a d :: st => scan n (a :: d :: st)
  | n + 1, .vec l :: st => scan n (l ++ st)

def fits (budget : Nat) (f : Form) : Bool := scan budget [f]

inductive Program | emacs | fast
deriving DecidableEq, Repr

/-- `usable`: the option names a program that can be run.  `bare`: neither a profile nor
directories for `load-path` were asked for. -/
def choose (usable bare : Bool) (budget : Nat) (f : Form) : Program :=
  if usable && bare && fits budget f then .fast else .emacs

/-! ## What is accepted -/

/-- `x` occurs in a form, at any depth and in any position. -/
inductive Occurs (x : Form) : Form → Prop
  | here : Occurs x x
  | car {a d} : Occurs x a → Occurs x (.cons a d)
  | cdr {a d} : Occurs x d → Occurs x (.cons a d)
  | elt {l e} : e ∈ l → Occurs x e → Occurs x (.vec l)

def Clean : Form → Prop
  | .sym s => symOk s = true
  | .other => False
  | _ => True

theorem scan_clean (n : Nat) (st : List Form) (h : scan n st = true) :
    ∀ f ∈ st, ∀ x, Occurs x f → Clean x := by
  induction n generalizing st with
  | zero => cases st with
    | nil => intro f hf; cases hf
    | cons a st => simp [scan] at h
  | succ n ih =>
    cases st with
    | nil => intro f hf; cases hf
    | cons a st =>
      intro f hf x hx
      cases a with
      | data =>
        rcases List.mem_cons.1 hf with rfl | hf
        · cases hx; trivial
        · exact ih st h f hf x hx
      | other => simp [scan] at h
      | sym s =>
        simp only [scan, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hf with rfl | hf
        · cases hx; exact h.1
        · exact ih st h.2 f hf x hx
      | cons a d =>
        have ih := ih (a :: d :: st) h
        rcases List.mem_cons.1 hf with rfl | hf
        · cases hx with
          | here => trivial
          | car hx => exact ih a (by simp) x hx
          | cdr hx => exact ih d (by simp) x hx
        · exact ih f (by simp [hf]) x hx
      | vec l =>
        have ih := ih (l ++ st) h
        rcases List.mem_cons.1 hf with rfl | hf
        · cases hx with
          | here => trivial
          | elt he hx => exact ih _ (List.mem_append_left _ he) x hx
        · exact ih f (List.mem_append_right _ hf) x hx

/-- In a form for the fast program every symbol that Emacs knows is on the list, quoted or not. -/
theorem fast_symbols (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) (s : Sym) (o : Occurs (.sym s) f) (k : s.known = true) :
    s.interned = true ∧ (s.constant = true ∨ s.allowed = true) := by
  have hf : fits budget f = true := by
    unfold choose at h; split at h
    · simp_all
    · cases h
  have c : symOk s = true := scan_clean budget [f] hf f (by simp) _ o
  simp only [symOk, k, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.false_and] at c
  exact ⟨c.1, by simpa using c.2⟩

/-- Nothing unprintable is sent to it. -/
theorem fast_readable (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) : ¬ Occurs .other f := by
  intro o
  have hf : fits budget f = true := by
    unfold choose at h; split at h
    · simp_all
    · cases h
  exact scan_clean budget [f] hf f (by simp) _ o

/-- Without the option, with a profile or with a `load-path`, the child is Emacs, as before. -/
theorem emacs_unless_asked (usable bare : Bool) (budget : Nat) (f : Form)
    (h : usable = false ∨ bare = false) : choose usable bare budget f = .emacs := by
  rcases h with rfl | rfl <;> simp [choose]

/-! ## The budget only refuses what is large -/

mutual
def Form.size : Form → Nat
  | .cons a d => 1 + a.size + d.size
  | .vec l => 1 + sizes l
  | _ => 1
def sizes : List Form → Nat
  | [] => 0
  | f :: l => f.size + sizes l
end

theorem sizes_append (a b : List Form) : sizes (a ++ b) = sizes a + sizes b := by
  induction a with
  | nil => simp [sizes]
  | cons x a ih => simp only [List.cons_append, sizes, ih]; omega

theorem scan_complete (n : Nat) (st : List Form) (hs : sizes st ≤ n)
    (h : ∀ f ∈ st, ∀ x, Occurs x f → Clean x) : scan n st = true := by
  induction n generalizing st with
  | zero => cases st with
    | nil => rfl
    | cons a st => cases a <;> simp [sizes, Form.size] at hs <;> omega
  | succ n ih =>
    cases st with
    | nil => rfl
    | cons a st =>
      have rest : ∀ f ∈ st, ∀ x, Occurs x f → Clean x := fun f hf => h f (.tail _ hf)
      cases a with
      | data => exact ih st (by simp [sizes, Form.size] at hs; omega) rest
      | other => exact (h .other (by simp) _ .here).elim
      | sym s =>
        simp only [scan, Bool.and_eq_true]
        exact ⟨h (.sym s) (by simp) _ .here, ih st (by simp [sizes, Form.size] at hs; omega) rest⟩
      | cons a d =>
        refine ih _ (by simp only [sizes, Form.size] at hs ⊢; omega) fun f hf x hx => ?_
        rcases List.mem_cons.1 hf with rfl | hf
        · exact h (.cons f d) (by simp) x (.car hx)
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact h (.cons a f) (by simp) x (.cdr hx)
          · exact rest f hf x hx
      | vec l =>
        refine ih _ (by rw [sizes_append]; simp only [sizes, Form.size] at hs; omega) fun f hf x hx => ?_
        rcases List.mem_append.1 hf with hf | hf
        · exact h (.vec l) (by simp) x (.elt hf hx)
        · exact rest f hf x hx

theorem fits_iff (budget : Nat) (f : Form) (hs : f.size ≤ budget) :
    fits budget f = true ↔ ∀ x, Occurs x f → Clean x :=
  ⟨fun h => scan_clean budget [f] h f (by simp),
   fun h => scan_complete budget [f] (by simp [sizes]; omega) (by simpa using h)⟩

/-- `(funcall 'delete-file "f")` is refused although no call of `delete-file` is written. -/
theorem quoted_function_refused :
    fits 100 (.cons (.sym ⟨true, false, true, true, false⟩)
      (.cons (.cons (.sym ⟨true, false, true, true, false⟩)
        (.cons (.sym ⟨true, false, false, true, false⟩) (.sym ⟨true, true, false, true, false⟩)))
        (.cons .data (.sym ⟨true, true, false, true, false⟩)))) = false := by decide

end Tuned.AsyncProgram
