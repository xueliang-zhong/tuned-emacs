/-
# `tuned-async-evaluate--fits-p` and `tuned-async-evaluate--choose-program`

A form for a child Emacs may run in a smaller program instead.  Whether it
may is decided from the symbols in it, wherever they stand: a function can be
called through a quoted name too, as in `(funcall 'delete-file f)`.  A symbol
that Emacs knows, as a function or a variable, has to be on a list of names
whose behaviour is compared; an unknown one is a local variable, a tag, or a
function the form defines.  Names that only the other program knows are
reserved, and refused.  So is what its reader might not understand.

`defun` is known and not on the list.  It is let through in one place, at the
head of a definition whose name is new: a definition of `car` would change
what the list says about `car`.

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
  /-- A function or a variable of this Emacs. -/
  known : Bool
  /-- Only the other program has something of this name. -/
  reserved : Bool
  /-- The symbol `defun`. -/
  definer : Bool
deriving DecidableEq, Repr

/-- The name means nothing yet, in either program. -/
def isNew (s : Sym) : Bool :=
  s.interned && !s.constant && !s.allowed && !s.known && !s.reserved && !s.definer

def symOk (s : Sym) : Bool :=
  isNew s || (s.interned && !s.definer && (s.constant || s.allowed))

/-- A Lisp form.  `data` is a number or a plain string, `other` anything unprintable. -/
inductive Form
  | data
  | other
  | sym (s : Sym)
  | cons (car cdr : Form)
  | vec (elements : List Form)

/-- For a cons whose head is `defun`: the rest of the definition, if its name is new. -/
def definition : Form → Form → Option (Option Form)
  | .sym s, d => if s.definer && s.interned then
      match d with
      | .cons (.sym n) rest => if isNew n then some (some rest) else some none
      | _ => some none
    else none
  | _, _ => none

/-- Take one form off the stack, and put its parts on it. -/
def scan : Nat → List Form → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, .data :: st => scan n st
  | _ + 1, .other :: _ => false
  | n + 1, .sym s :: st => symOk s && scan n st
  | n + 1, .cons a d :: st => match definition a d with
    | some (some rest) => scan n (rest :: st)
    | some none => false
    | none => scan n (a :: d :: st)
  | n + 1, .vec l :: st => scan n (l ++ st)

def fits (budget : Nat) (f : Form) : Bool := scan budget [f]

inductive Program | emacs | fast
deriving DecidableEq, Repr

/-- `usable`: the option names a program that can be run.  `bare`: neither a profile nor
directories for `load-path` were asked for. -/
def choose (usable bare : Bool) (budget : Nat) (f : Form) : Program :=
  if usable && bare && fits budget f then .fast else .emacs

/-! ## What is accepted

`Good f` says it without a search: every symbol may be seen, and `defun` stands only at the
head of the definition of a new name. -/

inductive Good : Form → Prop
  | data : Good .data
  | sym {s} : symOk s = true → Good (.sym s)
  | cons {a d} : definition a d = none → Good a → Good d → Good (.cons a d)
  | define {s n rest} : s.definer = true → s.interned = true → isNew n = true → Good rest →
      Good (.cons (.sym s) (.cons (.sym n) rest))
  | vec {l} : (∀ e ∈ l, Good e) → Good (.vec l)

theorem definition_define {a d rest : Form} (h : definition a d = some (some rest)) :
    ∃ s n, a = .sym s ∧ d = .cons (.sym n) rest ∧ s.definer = true ∧ s.interned = true ∧ isNew n = true := by
  unfold definition at h
  split at h
  · rename_i s
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      split at h
      · rename_i n r
        split at h
        · rename_i q; cases h; exact ⟨s, n, rfl, rfl, c.1, c.2, q⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem scan_good (n : Nat) (st : List Form) (h : scan n st = true) : ∀ f ∈ st, Good f := by
  induction n generalizing st with
  | zero => cases st with
    | nil => intro f hf; cases hf
    | cons a st => simp [scan] at h
  | succ n ih =>
    cases st with
    | nil => intro f hf; cases hf
    | cons a st =>
      intro f hf
      cases a with
      | data =>
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .data
        · exact ih st h f hf
      | other => simp [scan] at h
      | sym s =>
        simp only [scan, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .sym h.1
        · exact ih st h.2 f hf
      | cons a d =>
        simp only [scan] at h
        split at h
        · rename_i rest e
          obtain ⟨s, m, rfl, rfl, c1, c2, c3⟩ := definition_define e
          have ih := ih _ h
          rcases List.mem_cons.1 hf with rfl | hf
          · exact .define c1 c2 c3 (ih rest (by simp))
          · exact ih f (by simp [hf])
        · cases h
        · rename_i e
          have ih := ih _ h
          rcases List.mem_cons.1 hf with rfl | hf
          · exact .cons e (ih a (by simp)) (ih d (by simp))
          · exact ih f (by simp [hf])
      | vec l =>
        have ih := ih (l ++ st) h
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .vec fun e he => ih e (List.mem_append_left _ he)
        · exact ih f (List.mem_append_right _ hf)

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

theorem scan_complete (n : Nat) (st : List Form) (hs : sizes st ≤ n) (h : ∀ f ∈ st, Good f) :
    scan n st = true := by
  induction n generalizing st with
  | zero => cases st with
    | nil => rfl
    | cons a st => cases a <;> simp [sizes, Form.size] at hs <;> omega
  | succ n ih =>
    cases st with
    | nil => rfl
    | cons a st =>
      have rest : ∀ f ∈ st, Good f := fun f hf => h f (.tail _ hf)
      have ga := h a (by simp)
      cases ga with
      | data => exact ih st (by simp [sizes, Form.size] at hs; omega) rest
      | sym k =>
        simp only [scan, Bool.and_eq_true]
        exact ⟨k, ih st (by simp [sizes, Form.size] at hs; omega) rest⟩
      | cons e ga gd =>
        simp only [scan, e]
        refine ih _ (by simp only [sizes, Form.size] at hs ⊢; omega) fun f hf => ?_
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ga
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact gd
          · exact rest f hf
      | define c1 c2 c3 gr =>
        simp only [scan, definition, c1, c2, c3, Bool.and_self, ite_true]
        refine ih _ (by simp only [sizes, Form.size] at hs ⊢; omega) fun f hf => ?_
        rcases List.mem_cons.1 hf with rfl | hf
        · exact gr
        · exact rest f hf
      | vec gl =>
        refine ih _ (by rw [sizes_append]; simp only [sizes, Form.size] at hs; omega) fun f hf => ?_
        rcases List.mem_append.1 hf with hf | hf
        · exact gl f hf
        · exact rest f hf

/-- Within its budget the search accepts exactly the good forms. -/
theorem fits_iff (budget : Nat) (f : Form) (hs : f.size ≤ budget) : fits budget f = true ↔ Good f :=
  ⟨fun h => scan_good budget [f] h f (by simp),
   fun h => scan_complete budget [f] (by simp [sizes]; omega) (by simpa using h)⟩

/-! ## What that means for a form that leaves Emacs -/

/-- `x` occurs in a form, at any depth and in any position. -/
inductive Occurs (x : Form) : Form → Prop
  | here : Occurs x x
  | car {a d} : Occurs x a → Occurs x (.cons a d)
  | cdr {a d} : Occurs x d → Occurs x (.cons a d)
  | elt {l e} : e ∈ l → Occurs x e → Occurs x (.vec l)

/-- A part of a good form is good, or is the head of a definition: `defun` itself, or what
follows it. -/
theorem good_occurs {x f : Form} (g : Good f) (o : Occurs x f) :
    Good x ∨ (∃ s, x = .sym s ∧ s.definer = true ∧ s.interned = true) ∨
      ∃ n rest, x = .cons (.sym n) rest ∧ isNew n = true ∧ Good rest := by
  induction g with
  | data => cases o; exact .inl .data
  | sym k => cases o; exact .inl (.sym k)
  | cons e ga gd iha ihd => cases o with
    | here => exact .inl (.cons e ga gd)
    | car o => exact iha o
    | cdr o => exact ihd o
  | define c1 c2 c3 gr ih => cases o with
    | here => exact .inl (.define c1 c2 c3 gr)
    | car o => cases o; exact .inr (.inl ⟨_, rfl, c1, c2⟩)
    | cdr o => cases o with
      | here => exact .inr (.inr ⟨_, _, rfl, c3, gr⟩)
      | car o => cases o; exact .inl (.sym (by simp [symOk, c3]))
      | cdr o => exact ih o
  | vec gl ih => cases o with
    | here => exact .inl (.vec gl)
    | elt he o => exact ih _ he o

theorem fast_good (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) : Good f := by
  unfold choose at h; split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    exact scan_good budget [f] c.2 f (by simp)
  · cases h

/-- In a form for the fast program every symbol that Emacs knows is on the list, quoted or
not, or is a `defun`; and no name is one that only the fast program has. -/
theorem fast_symbols (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) (s : Sym) (o : Occurs (.sym s) f) :
    s.interned = true ∧ (s.known = true → s.constant = true ∨ s.allowed = true ∨ s.definer = true) ∧
      (s.reserved = true → s.constant = true ∨ s.allowed = true ∨ s.definer = true) := by
  rcases good_occurs (fast_good usable bare budget f h) o with g | ⟨s', e, c1, c2⟩ | ⟨_, _, e, _⟩
  · cases g with
    | sym k =>
      simp only [symOk, isNew, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at k
      rcases k with k | k
      · simp [k]
      · refine ⟨k.1.1, ?_, ?_⟩ <;> intro _ <;> rcases k.2 with k | k <;> simp [k]
  · cases e; exact ⟨c2, fun _ => .inr (.inr c1), fun _ => .inr (.inr c1)⟩
  · cases e

/-- Whatever such a form defines is new: nothing on the list can change its meaning. -/
theorem fast_definitions (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) (s : Sym) (d : Form) (hs : s.definer = true)
    (o : Occurs (.cons (.sym s) d) f) : ∃ n rest, d = .cons (.sym n) rest ∧ isNew n = true := by
  rcases good_occurs (fast_good usable bare budget f h) o with g | ⟨_, e, _⟩ | ⟨n, _, e, c, _⟩
  · cases g with
    | cons e ga _ =>
      cases ga with
      | sym k => simp [symOk, isNew, hs] at k
    | define _ _ c _ => exact ⟨_, _, rfl, c⟩
  · cases e
  · cases e; simp [isNew, hs] at c

/-- Nothing unprintable is sent to it. -/
theorem fast_readable (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) : ¬ Occurs .other f := by
  intro o
  rcases good_occurs (fast_good usable bare budget f h) o with g | ⟨_, e, _⟩ | ⟨_, _, e, _⟩
  · cases g
  · cases e
  · cases e

/-- Without the option, with a profile or with a `load-path`, the child is Emacs, as before. -/
theorem emacs_unless_asked (usable bare : Bool) (budget : Nat) (f : Form)
    (h : usable = false ∨ bare = false) : choose usable bare budget f = .emacs := by
  rcases h with rfl | rfl <;> simp [choose]

/-! ## Examples -/

def list : List Form → Form
  | [] => .sym ⟨true, true, false, true, false, false⟩
  | f :: l => .cons f (list l)
private def onList : Form := .sym ⟨true, false, true, true, false, false⟩
private def known : Form := .sym ⟨true, false, false, true, false, false⟩
private def fresh : Form := .sym ⟨true, false, false, false, false, false⟩
private def defun : Form := .sym ⟨true, false, false, true, false, true⟩

/-- `(funcall 'delete-file "f")` is refused although no call of `delete-file` is written. -/
theorem quoted_function_refused : fits 100 (list [onList, list [onList, known], .data]) = false := by decide
/-- `(defun f (x) (car x))` is accepted, `(defun car (x) x)` and `(funcall 'defun)` are not. -/
theorem new_definition_accepted :
    fits 100 (list [defun, fresh, list [fresh], list [onList, fresh]]) = true := by decide
theorem redefinition_refused : fits 100 (list [defun, onList, list [fresh], fresh]) = false := by decide
theorem quoted_defun_refused : fits 100 (list [onList, list [onList, defun]]) = false := by decide

end Tuned.AsyncProgram
