/-
# Async eshell: every script, any depth, any length

`AsyncEshellScript` cuts characters and refuses what it does not know.  Here
the structure of a shell script itself is modelled, so that nothing need be
refused.

A script is a list of items.  An item is a word or an operator, or a *block*:
anything that opens and closes, `( … )`, `{ … }`, `if … fi`, `for … done`,
`case … esac`, `$( … )`, quotes, a here-document.  Its body is again a
script.  Every compound form of `sh` is such a block, so these trees cover
every nesting.

* G1 the cut is right: scanning the flat tokens with a depth counter finds
  exactly the operators of the top level, for every script.
* G2 nothing inside a block is ever cut, however deep.
* G3 nothing is lost.
* G4 pipes and `&` stay inside their part.
* G5 running the parts one at a time is what `sh` does, for every meaning the
  commands may have and any state that lives outside one `sh`.
* G6 where parts share state inside one `sh` (a shell variable), it is not:
  the condition for G5 is stated, and the counterexample.
-/

namespace Tuned.AsyncEshellGrammar

inductive Op | seq | and | or
  deriving DecidableEq, Repr

inductive Tok
  | word (text : String)    -- a word, `|`, `&`, a redirection
  | op (op : Op)            -- `;` or newline, `&&`, `||`
  | open_ (text : String)
  | close (text : String)
  deriving DecidableEq, Repr

inductive Item
  | word (text : String)
  | op (op : Op)
  | block (opener closer : String) (body : List Item)

/-! ## The tokens of a script -/

mutual
def Item.flat : Item → List Tok
  | .word t => [.word t]
  | .op o => [.op o]
  | .block a b body => .open_ a :: flats body ++ [.close b]

def flats : List Item → List Tok
  | [] => []
  | i :: rest => i.flat ++ flats rest
end

/-! ## Cutting

The first part, and the parts after it each with the operator before it. -/

structure Cut (α : Type) where
  first : List α
  rest : List (Op × List α)
  deriving Repr

def Cut.push {α} (x : α) (c : Cut α) : Cut α := { c with first := x :: c.first }

def Cut.sep {α} (o : Op) (c : Cut α) : Cut α :=
  { first := [], rest := (o, c.first) :: c.rest }

def Cut.prepend {α} (xs : List α) (c : Cut α) : Cut α :=
  { c with first := xs ++ c.first }

/-- The scanner: cut at an operator only at depth zero. -/
def scan : Nat → List Tok → Cut Tok
  | _, [] => ⟨[], []⟩
  | d, .open_ a :: rest => (scan (d + 1) rest).push (.open_ a)
  | d, .close b :: rest => (scan (d - 1) rest).push (.close b)
  | 0, .op o :: rest => (scan 0 rest).sep o
  | d + 1, .op o :: rest => (scan (d + 1) rest).push (.op o)
  | d, .word t :: rest => (scan d rest).push (.word t)

/-- What the cut should be: at the operators that are items of the top level. -/
def top : List Item → Cut Tok
  | [] => ⟨[], []⟩
  | .op o :: rest => (top rest).sep o
  | i :: rest => (top rest).prepend i.flat

/-! ## Inside a block nothing is cut -/

theorem prepend_push {α} (x : α) (xs : List α) (c : Cut α) :
    (c.prepend xs).push x = c.prepend (x :: xs) := by
  simp [Cut.push, Cut.prepend]

theorem prepend_prepend {α} (xs ys : List α) (c : Cut α) :
    (c.prepend ys).prepend xs = c.prepend (xs ++ ys) := by
  simp [Cut.prepend, List.append_assoc]

mutual
/-- G2 for one item: at any depth above zero it is passed over whole. -/
theorem scan_item_deep (i : Item) (d : Nat) (after : List Tok) :
    scan (d + 1) (i.flat ++ after) = (scan (d + 1) after).prepend i.flat := by
  cases i with
  | word t => simp [Item.flat, scan, Cut.push, Cut.prepend]
  | op o => simp [Item.flat, scan, Cut.push, Cut.prepend]
  | block a b body =>
      simp only [Item.flat, List.cons_append, List.append_assoc, scan,
        List.nil_append]
      rw [scan_list_deep body (d + 1) (.close b :: after)]
      simp [scan, Cut.push, Cut.prepend, List.append_assoc]

theorem scan_list_deep (l : List Item) (d : Nat) (after : List Tok) :
    scan (d + 1) (flats l ++ after) = (scan (d + 1) after).prepend (flats l) := by
  cases l with
  | nil => simp [flats, Cut.prepend]
  | cons i rest =>
      simp only [flats, List.append_assoc]
      rw [scan_item_deep i d, scan_list_deep rest d, prepend_prepend]
end

/-- **G1**, for every script: the scanner's cut is the top level's. -/
theorem scan_is_top (l : List Item) : scan 0 (flats l) = top l := by
  induction l with
  | nil => simp [flats, scan, top]
  | cons i rest ih =>
      cases i with
      | word t => simp [flats, Item.flat, scan, top, ih, Cut.push, Cut.prepend]
      | op o => simp [flats, Item.flat, scan, top, ih]
      | block a b body =>
          have inner := scan_list_deep body 0 (.close b :: flats rest)
          simp only [flats, Item.flat, List.cons_append, List.append_assoc,
            List.nil_append, scan, top]
          rw [inner]
          simp [scan, ih, Cut.push, Cut.prepend, List.append_assoc]

/-- G2: a script that is one block, however deep and long, is one part. -/
theorem a_block_is_one_part (a b : String) (body : List Item) :
    (scan 0 (flats [.block a b body])).rest = [] := by
  rw [scan_is_top]
  simp [top, Cut.prepend]

/-! ## Nothing is lost -/

def opToks (p : Op × List Tok) : List Tok := .op p.1 :: p.2

def Cut.toks (c : Cut Tok) : List Tok := c.first ++ c.rest.flatMap opToks

/-- G3, for any tokens, balanced or not. -/
theorem scan_lossless (d : Nat) (ts : List Tok) : (scan d ts).toks = ts := by
  induction d, ts using scan.induct <;>
    simp_all [scan, Cut.toks, Cut.push, Cut.sep, opToks]

/-- G4: a word, a `|` or `&` among them, never ends a part. -/
theorem words_do_not_cut (words : List String) :
    (scan 0 (words.map .word)).rest = [] := by
  induction words with
  | nil => simp [scan]
  | cons w rest ih => simp [scan, Cut.push, ih]

/-! ## Running part by part

A state is what outlives one `sh` (the folder, the environment, the status)
and what does not (shell variables).  What a command does is left open. -/

structure State (Shared Local : Type) where
  shared : Shared
  local_ : Local
  ok : Bool

variable {S L Part : Type}

def runs (op : Op) (ok : Bool) : Bool :=
  match op with
  | .seq => true
  | .and => ok
  | .or => !ok

/-- One `sh` for the whole line: everything carries over. -/
def whole (exec : Part → State S L → State S L) :
    State S L → List (Op × Part) → State S L
  | s, [] => s
  | s, (op, p) :: rest =>
      if runs op s.ok then whole exec (exec p s) rest else whole exec s rest

/-- One `sh` for each part: the local state starts again. -/
def apart (fresh : L) (exec : Part → State S L → State S L) :
    State S L → List (Op × Part) → State S L
  | s, [] => s
  | s, (op, p) :: rest =>
      if runs op s.ok then
        apart fresh exec (exec p { s with local_ := fresh }) rest
      else apart fresh exec s rest

/-- A part whose effect on what outlives it does not depend on the locals. -/
def Independent (fresh : L) (exec : Part → State S L → State S L) (p : Part) :
    Prop :=
  ∀ s, (exec p { s with local_ := fresh }).shared = (exec p s).shared ∧
    (exec p { s with local_ := fresh }).ok = (exec p s).ok

/-- **G5**, for every command meaning, every script length: same folder, same
environment, same status, when no part reads what another left in `sh`. -/
theorem apart_is_whole (fresh : L) (exec : Part → State S L → State S L)
    (indep : ∀ p, Independent fresh exec p) (line : List (Op × Part)) :
    ∀ a b : State S L, a.shared = b.shared → a.ok = b.ok →
      (apart fresh exec a line).shared = (whole exec b line).shared ∧
        (apart fresh exec a line).ok = (whole exec b line).ok := by
  induction line with
  | nil => intro a b hs ho; exact ⟨hs, ho⟩
  | cons head tail ih =>
      intro a b hs ho
      obtain ⟨op, p⟩ := head
      simp only [apart, whole, ho]
      split
      · have same : (⟨a.shared, fresh, b.ok⟩ : State S L) =
            ⟨b.shared, fresh, b.ok⟩ := by rw [hs]
        refine ih _ _ ?_ ?_
        · rw [same]; exact (indep p b).1
        · rw [same]; exact (indep p b).2
      · exact ih a b hs ho

/-- G6: `X=1; echo $X`.  The second part reads a shell variable the first one
set, and apart it is gone. -/
def setOrRead (set : Bool) (s : State (List Bool) Bool) :
    State (List Bool) Bool :=
  if set then { s with local_ := true }
  else { s with shared := s.local_ :: s.shared }

theorem apart_loses_a_shell_variable :
    (apart false setOrRead ⟨[], false, true⟩ [(.seq, true), (.seq, false)]).shared
      ≠ (whole setOrRead ⟨[], false, true⟩ [(.seq, true), (.seq, false)]).shared
    := by decide

/-- So the rule: run apart only a line in which no part needs another's
locals; else the whole line goes to one shell. -/
def splittable (usesLocals : Part → Bool) (line : List (Op × Part)) : Bool :=
  line.all fun p => !usesLocals p.2

theorem splittable_parts_are_independent (usesLocals : Part → Bool)
    (line : List (Op × Part)) (h : splittable usesLocals line = true) :
    ∀ p ∈ line, usesLocals p.2 = false := by
  intro p mem
  have := List.all_eq_true.mp h p mem
  simpa using this

end Tuned.AsyncEshellGrammar
