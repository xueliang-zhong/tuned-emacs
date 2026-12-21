import Tuned.LeanLens

/-
# What the window of F8 says of a `rw`, a `simp` and an `omega`

The Lisp is `tuned-lean-lens--entries`, `tuned-lean-lens--differing`,
`tuned-lean-lens--number`, `tuned-lean-lens--split-top`,
`tuned-lean-lens--linear`, `tuned-lean-lens--omega-constraint`,
`tuned-lean-lens--omega-vectors`, `tuned-lean-lens--omega-facts` and
`tuned-lean-lens--omega-text-of` in `../../lisp/tuned-lean-lens.el`.

Lean writes the steps of a `rw` as goals, and the work of an `omega` as a
trace.  The window shows the lines of a goal that a step changed, and reads
the trace into: the atoms, the facts the contradiction used, and how they
add up to it.  What is trusted is the text Lean writes; what is modelled is
what is done with it, and every piece of it is a function here that the
Lisp is tested against (`tuned-check`, behind `tests/tuned-pure-model-tests.el`).

## Goals

* L1 Lines are grouped without losing, adding or reordering any of them,
  and a line that goes on from another (indented, or not a `[omega]` line)
  is always in the group of the line it goes on from.
* L2 The lines shown of a goal after a step are whole groups of its lines:
  the first line of a hypothesis or of the goal is never shown without
  the lines that go on from it, nor those lines without it.
* L3 Something is shown whenever the goal has a line, and what is shown is
  new when anything is new.
* L4 A list split at its top-level commas loses nothing: put back together
  with the commas it is the list.
* L5 What is written for a linear form says the form: its value is the sum of
  the coefficients times the atoms, and the constant, and no term has a
  coefficient of zero.
* L6 A constraint read from Lean's `Adding proof of` line has one coefficient
  for each atom, the last one Lean wrote for it, or zero.
* L7 Each `assumption N` of a justification is written as the fact it
  names, and the facts listed above it are exactly the ones named, once each,
  in order.
* L8 What a case adds to the facts is forgotten when the case ends.
* L9 The sections of a tactic come in one order: what is to be proved or the
  goals before, then what the steps of a `rw` did, then what Lean says (what
  `simp` used, an `omega`), then the goals after; each at most once, and what
  Lean says and the goals after only where the goals are known.
-/

namespace Tuned.LeanLensOmega

/-! ## Groups of lines -/

/-- L1: a line for which `cont` holds goes on from the group before it; the
first line of all starts a group whatever it is. -/
def groups (cont : String → Bool) : List String → List (List String)
  | [] => []
  | l :: ls =>
    match groups cont ls with
    | [] => [[l]]
    | [] :: gs => [l] :: [] :: gs
    | (h :: g) :: gs =>
      if cont h then (l :: h :: g) :: gs else [l] :: (h :: g) :: gs

/-- L1: nothing lost, added or reordered. -/
theorem groups_flatten (cont : String → Bool) (ls : List String) :
    (groups cont ls).flatten = ls := by
  induction ls with
  | nil => simp [groups]
  | cons l ls ih =>
    simp only [groups]
    split
    · rename_i h
      rw [h] at ih
      simp_all
    · rename_i gs h
      rw [h] at ih
      simp_all
    · rename_i h g gs hg
      rw [hg] at ih
      split <;> simp_all

/-- L1: no group is empty. -/
theorem groups_nonempty (cont : String → Bool) (ls : List String) :
    ∀ g ∈ groups cont ls, g ≠ [] := by
  induction ls with
  | nil => simp [groups]
  | cons l ls ih =>
    simp only [groups]
    split
    · simp
    · rename_i gs h
      rw [h] at ih
      exact absurd rfl (ih [] (by simp))
    · rename_i h g gs hg
      rw [hg] at ih
      split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact ih x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact ih x hx

/-- L1: a line that is not the first of its group goes on from the line
before it. -/
theorem groups_tail_cont (cont : String → Bool) (ls : List String) :
    ∀ g ∈ groups cont ls, ∀ x ∈ g.tail, cont x = true := by
  induction ls with
  | nil => simp [groups]
  | cons l ls ih =>
    simp only [groups]
    split
    · simp
    · rename_i gs h
      rw [h] at ih
      intro g hg x hx
      rcases List.mem_cons.mp hg with rfl | hg
      · simp at hx
      · rcases List.mem_cons.mp hg with rfl | hg
        · simp at hx
        · exact ih g (List.mem_cons_of_mem _ hg) x hx
    · rename_i h g gs hg
      rw [hg] at ih
      split
      · rename_i hc
        intro g' hg' x hx
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp only [List.tail_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact ih (h :: g) (by simp) x (by simpa using hx)
        · exact ih g' (List.mem_cons_of_mem _ hg') x hx
      · intro g' hg' x hx
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp at hx
        · exact ih g' hg' x hx

/-- L1: and a group that is not the first starts with a line that goes on
from none. -/
theorem groups_head_free (cont : String → Bool) (ls : List String) :
    ∀ gs, groups cont ls = gs →
      ∀ g ∈ gs.tail, ∀ h ∈ g.head?, cont h = false := by
  induction ls with
  | nil => intro gs hgs; subst hgs; simp [groups]
  | cons l ls ih =>
    intro gs hgs
    simp only [groups] at hgs
    split at hgs
    · subst hgs; simp
    · rename_i gs' h
      exact absurd rfl (groups_nonempty cont ls [] (by rw [h]; simp))
    · rename_i h g gs' hg
      split at hgs
      · subst hgs
        have := ih _ hg
        simpa using this
      · rename_i hc
        subst hgs
        intro g' hg' h' hh'
        simp only [List.tail_cons] at hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · simp at hh'; subst hh'; simpa using hc
        · exact ih _ hg g' hg' h' hh'

/-- The lines of the goals of `lines` that `previous` lacks: the groups of
`lines` that are not groups of `previous`, or all of them when there are none. -/
def shownGroups (cont : String → Bool) (previous lines : List String) :
    List (List String) :=
  let old := groups cont previous
  let all := groups cont lines
  let new := all.filter (fun g => !old.contains g)
  if new.isEmpty then all else new

def differing (cont : String → Bool) (previous lines : List String) :
    List String :=
  (shownGroups cont previous lines).flatten

/-- L2: what is shown is groups of the goal, whole. -/
theorem shown_groups_whole (cont : String → Bool) (previous lines : List String) :
    ∀ g ∈ shownGroups cont previous lines, g ∈ groups cont lines := by
  intro g hg
  unfold shownGroups at hg
  simp only at hg
  split at hg
  · exact hg
  · exact (List.mem_filter.mp hg).1

/-- L2: so a line is shown only if it is a line of the goal. -/
theorem differing_sub (cont : String → Bool) (previous lines : List String) :
    ∀ x ∈ differing cont previous lines, x ∈ lines := by
  intro x hx
  unfold differing at hx
  rw [List.mem_flatten] at hx
  obtain ⟨g, hg, hx⟩ := hx
  have hg := shown_groups_whole cont previous lines g hg
  have : x ∈ (groups cont lines).flatten := List.mem_flatten.mpr ⟨g, hg, hx⟩
  rwa [groups_flatten] at this

/-- L2: a line that goes on from another is shown only with its group, so
with the line it goes on from. -/
theorem differing_keeps_heads (cont : String → Bool) (previous lines : List String) :
    ∀ g ∈ shownGroups cont previous lines, ∀ x ∈ g.tail, cont x = true :=
  fun g hg => groups_tail_cont cont lines g (shown_groups_whole cont previous lines g hg)

/-- L3: something is shown whenever there is something to show. -/
theorem differing_nonempty (cont : String → Bool) (previous lines : List String)
    (h : lines ≠ []) : differing cont previous lines ≠ [] := by
  unfold differing shownGroups
  simp only
  have hall : groups cont lines ≠ [] := by
    intro e
    have := groups_flatten cont lines
    rw [e] at this
    simp at this
    exact h this
  split
  · rename_i hn
    intro e
    have hne := groups_flatten cont lines
    have : (groups cont lines).flatten = [] := e
    rw [hne] at this
    exact h this
  · rename_i hn
    intro e
    have hne : ((groups cont lines).filter fun g => !(groups cont previous).contains g) ≠ [] := by
      intro e'
      exact hn (by rw [e']; rfl)
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
    have hg' := (List.mem_filter.mp hg).1
    have hgne := groups_nonempty cont lines g hg'
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hgne
    have : x ∈ ((groups cont lines).filter fun g => !(groups cont previous).contains g).flatten :=
      List.mem_flatten.mpr ⟨g, hg, hx⟩
    rw [e] at this
    simp at this

/-- L3: what is shown is new when anything is new. -/
theorem shown_new (cont : String → Bool) (previous lines : List String)
    (h : ∃ g ∈ groups cont lines, g ∉ groups cont previous) :
    ∀ g ∈ shownGroups cont previous lines, g ∉ groups cont previous := by
  intro g hg
  unfold shownGroups at hg
  simp only at hg
  split at hg
  · rename_i hn
    exfalso
    obtain ⟨g', hg', hn'⟩ := h
    have : g' ∈ (groups cont lines).filter fun g => !(groups cont previous).contains g := by
      simp [List.mem_filter, hg', hn']
    simp_all [List.isEmpty_iff]
  · have := (List.mem_filter.mp hg).2
    simpa using this

/-- L3: and all of it, when nothing is new. -/
theorem shown_all (cont : String → Bool) (previous lines : List String)
    (h : ∀ g ∈ groups cont lines, g ∈ groups cont previous) :
    shownGroups cont previous lines = groups cont lines := by
  unfold shownGroups
  simp only
  have : (groups cont lines).filter (fun g => !(groups cont previous).contains g) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    simpa using h g hg
  rw [this]; simp

/-! ## The number of a step -/

/-- The circled digits, as the mode line has them. -/
def digits : List Char := "❶❷❸❹❺❻❼❽❾".toList

/-- The number of a step or a fact: a circled digit when `ok` says the
display has it, else the number in parentheses. -/
def number (ok : Char → Bool) (n : Nat) : String :=
  match digits[n - 1]? with
  | some d => if 0 < n && ok d then String.singleton d else s!"({n})"
  | none => s!"({n})"

theorem digits_nodup : digits.Nodup := by decide

/-- Nine digits. -/
theorem digits_length : digits.length = 9 := by decide

/-- L7: a number in 1 to 9 is a digit where the display has it. -/
theorem number_digit (ok : Char → Bool) (n : Nat) (h1 : 1 ≤ n) (h9 : n ≤ 9)
    (hok : ok (digits[n - 1]'(by rw [digits_length]; omega)) = true) :
    number ok n = String.singleton (digits[n - 1]'(by rw [digits_length]; omega)) := by
  unfold number
  have hl : n - 1 < digits.length := by rw [digits_length]; omega
  rw [List.getElem?_eq_getElem hl]
  simp [hok]
  omega

/-- L7: any other is in parentheses. -/
theorem number_paren (ok : Char → Bool) (n : Nat) (h : 9 < n) :
    number ok n = s!"({n})" := by
  unfold number
  have : digits[n - 1]? = none := by
    rw [List.getElem?_eq_none_iff, digits_length]; omega
  rw [this]

/-! ## A list split at its top-level commas -/

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimChars (s : List Char) : List Char :=
  ((s.dropWhile isWs).reverse.dropWhile isWs).reverse

def trim (s : String) : String := String.ofList (trimChars s.toList)

def trimRight (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile isWs).reverse)

def leading (s : String) : Nat := (s.toList.takeWhile isWs).length

def depthDelta (c : Char) : Int :=
  if c == '(' || c == '[' || c == '{' then 1
  else if c == ')' || c == ']' || c == '}' then -1
  else 0

/-- The parts of `s`, cut at the commas that are not inside brackets,
untrimmed; `cur` is the part being read, backwards. -/
def splitRaw : Int → List Char → List Char → List (List Char)
  | _, cur, [] => [cur.reverse]
  | d, cur, c :: cs =>
    if c == ',' && d == 0 then cur.reverse :: splitRaw d [] cs
    else splitRaw (d + depthDelta c) (c :: cur) cs

/-- An empty list has no part, not one that is empty. -/
def splitTop (s : List Char) : List (List Char) :=
  if (trimChars s).isEmpty then [] else (splitRaw 0 [] s).map trimChars

theorem splitRaw_ne_nil (s : List Char) :
    ∀ (d : Int) (cur : List Char), splitRaw d cur s ≠ [] := by
  induction s with
  | nil => intro d cur; simp [splitRaw]
  | cons c cs ih =>
    intro d cur
    simp only [splitRaw]
    split
    · simp
    · exact ih _ _

/-- L4: nothing is lost. -/
theorem splitRaw_join (s : List Char) :
    ∀ (d : Int) (cur : List Char),
      List.intercalate [','] (splitRaw d cur s) = cur.reverse ++ s := by
  induction s with
  | nil => intro d cur; simp [splitRaw, List.intercalate]
  | cons c cs ih =>
    intro d cur
    simp only [splitRaw]
    split
    · rename_i h
      have hc : c = ',' := by simpa using (Bool.and_eq_true_iff.mp h).1
      subst hc
      rw [List.intercalate_cons_of_ne_nil (splitRaw_ne_nil cs d [])]
      rw [ih d []]
      simp
    · rw [ih]; simp



/-! ## A linear form -/

/-- A term: a coefficient and an atom, or a constant. -/
abbrev Term := Int × Option String

/-- The terms of the form `cs · atoms + c`: the atoms with a coefficient
that is not zero, and the constant when it is not zero. -/
def terms (cs : List Int) (atoms : List String) (c : Int) : List Term :=
  ((cs.zip atoms).filter (fun p => p.1 != 0)).map (fun p => (p.1, some p.2)) ++
    (if c != 0 then [(c, none)] else [])

def value (v : String → Int) : Term → Int
  | (k, some a) => k * v a
  | (k, none) => k

def sumTerms (v : String → Int) (ts : List Term) : Int := (ts.map (value v)).sum

def dot (v : String → Int) (cs : List Int) (atoms : List String) : Int :=
  ((cs.zip atoms).map fun p => p.1 * v p.2).sum

theorem terms_aux (v : String → Int) (l : List (Int × String)) :
    (((l.filter (fun p => p.1 != 0)).map (fun p => ((p.1, some p.2) : Term))).map
        (value v)).sum = (l.map fun p => p.1 * v p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_map] at ih ⊢
    by_cases h : p.1 = 0
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih, Function.comp, value]

/-- L5: the terms are the form: their value is its value. -/
theorem terms_value (v : String → Int) (cs : List Int) (atoms : List String)
    (c : Int) : sumTerms v (terms cs atoms c) = dot v cs atoms + c := by
  unfold sumTerms terms dot
  rw [List.map_append, List.sum_append, terms_aux]
  by_cases h : c = 0
  · simp [h]
  · simp [h, value]

/-- L5: no term has a coefficient of zero. -/
theorem terms_nonzero (cs : List Int) (atoms : List String) (c : Int) :
    ∀ t ∈ terms cs atoms c, t.1 ≠ 0 := by
  intro t ht
  unfold terms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hp).2
    simpa using this
  · by_cases hc : c = 0
    · simp [hc] at h
    · simp [hc] at h
      subst h
      simpa using hc

/-- The sign and the size of a term: what is written of it. -/
def piece (t : Term) : Bool × Nat × Option String :=
  (decide (t.1 < 0), t.1.natAbs, t.2)

/-- L5: the sign and the size say the coefficient. -/
theorem piece_faithful (t : Term) :
    (if (piece t).1 then -(((piece t).2.1 : Nat) : Int) else (((piece t).2.1 : Nat) : Int)) = t.1 := by
  unfold piece
  simp only
  by_cases h : t.1 < 0
  · simp [h]; omega
  · simp [h]; omega

def pieceText (p : Bool × Nat × Option String) : String :=
  match p.2.2 with
  | some a => if p.2.1 == 1 then a else s!"{p.2.1}·{a}"
  | none => toString p.2.1

/-- The form as text: the first sign before it, the others between. -/
def render (ts : List Term) : String :=
  match ts.map piece with
  | [] => "0"
  | p :: ps =>
    (if p.1 then "-" else "") ++ pieceText p ++
      String.join (ps.map fun q => (if q.1 then " - " else " + ") ++ pieceText q)

theorem render_nil : render [] = "0" := rfl

def linear (cs : List Int) (atoms : List String) (c : Int) : String :=
  render (terms cs atoms c)

/-! ## A constraint of Lean -/

/-- What Lean writes in a constraint: `c * xN`, or a constant. -/
inductive Item where
  | coef (c : Int) (n : Nat)
  | const (c : Int)

/-- L6: a coefficient goes to the atom its number names, when there is one;
a constant is the constant. -/
def fill (len : Nat) : List Int × Int → Item → List Int × Int
  | (cs, k), .coef c n => if 0 < n ∧ n ≤ len then (cs.set (n - 1) c, k) else (cs, k)
  | (cs, _), .const c => (cs, c)

def readItems (len : Nat) (items : List Item) : List Int × Int :=
  items.foldl (fill len) (List.replicate len 0, 0)

/-- The last coefficient written for the atom numbered `m`. -/
def lastCoef (m : Nat) : List Item → Option Int
  | [] => none
  | it :: rest =>
    match lastCoef m rest with
    | some v => some v
    | none => match it with
      | .coef c n => if n = m then some c else none
      | .const _ => none

theorem fill_length (len : Nat) (st : List Int × Int) (it : Item)
    (h : st.1.length = len) : (fill len st it).1.length = len := by
  obtain ⟨cs, k⟩ := st
  cases it <;> simp [fill, h] <;> split <;> simp [h]

theorem fold_length (len : Nat) (items : List Item) :
    ∀ (st : List Int × Int), st.1.length = len →
      (items.foldl (fill len) st).1.length = len := by
  induction items with
  | nil => intro st h; simpa using h
  | cons it rest ih =>
    intro st h
    exact ih _ (fill_length len st it h)

/-- L6: one coefficient for each atom. -/
theorem read_length (len : Nat) (items : List Item) :
    (readItems len items).1.length = len :=
  fold_length len items _ (by simp)

theorem fold_get (len : Nat) (items : List Item) :
    ∀ (st : List Int × Int), st.1.length = len → ∀ k, k < len →
      (items.foldl (fill len) st).1[k]? =
        some (match lastCoef (k + 1) items with
              | some v => v
              | none => st.1[k]?.getD 0) := by
  induction items with
  | nil =>
    intro st h k hk
    have : k < st.1.length := by omega
    simp [lastCoef, List.getElem?_eq_getElem this]
  | cons it rest ih =>
    intro st h k hk
    simp only [List.foldl_cons]
    have hlen := fill_length len st it h
    rw [ih _ hlen k hk]
    congr 1
    obtain ⟨cs, c0⟩ := st
    simp only at h
    simp only [lastCoef]
    cases hr : lastCoef (k + 1) rest with
    | some v => simp
    | none =>
      cases it with
      | const c => simp [fill]
      | coef c n =>
        simp only [fill]
        by_cases hn : 0 < n ∧ n ≤ len
        · simp only [hn, and_self, ite_true]
          have hk' : k < cs.length := by omega
          have hnl : n - 1 < cs.length := by omega
          by_cases hnk : n = k + 1
          · subst hnk
            simp [List.getElem?_set, hk']
          · have : n - 1 ≠ k := by omega
            simp [List.getElem?_set, this, hnk]
        · simp only [hn, ite_false]
          have : ¬ n = k + 1 := by omega
          simp [this]

/-- L6: the coefficient of an atom is the last Lean wrote for it, or zero. -/
theorem read_get (len : Nat) (items : List Item) (k : Nat) (hk : k < len) :
    (readItems len items).1[k]? = some ((lastCoef (k + 1) items).getD 0) := by
  have := fold_get len items (List.replicate len 0, 0) (by simp) k hk
  unfold readItems
  rw [this]
  cases hl : lastCoef (k + 1) items <;> simp [hk]

/-- L6: and the constant is the last Lean wrote. -/
def lastConst : List Item → Option Int
  | [] => none
  | it :: rest =>
    match lastConst rest with
    | some v => some v
    | none => match it with
      | .const c => some c
      | .coef _ _ => none

theorem fold_const (len : Nat) (items : List Item) :
    ∀ (st : List Int × Int),
      (items.foldl (fill len) st).2 = (lastConst items).getD st.2 := by
  induction items with
  | nil => intro st; simp [lastConst]
  | cons it rest ih =>
    intro st
    simp only [List.foldl_cons]
    rw [ih]
    obtain ⟨cs, c0⟩ := st
    simp only [lastConst]
    cases hr : lastConst rest with
    | some v => simp
    | none =>
      cases it with
      | const c => simp [fill]
      | coef c n => simp only [fill]; split <;> simp

theorem read_const (len : Nat) (items : List Item) :
    (readItems len items).2 = (lastConst items).getD 0 := by
  unfold readItems
  rw [fold_const]



/-! ## What is written over and over: numbers, vectors, facts -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitsNat (cs : List Char) : Int :=
  (cs.takeWhile isDigit).foldl (fun a c => 10 * a + ((c.toNat - 48 : Nat) : Int)) 0

/-- Emacs' `string-to-number` on a whole number: blanks, a sign, the digits
it starts with, else zero. -/
def s2n (s : List Char) : Int :=
  match s.dropWhile (fun c => c == ' ' || c == '\t') with
  | '-' :: r => - digitsNat r
  | '+' :: r => digitsNat r
  | r => digitsNat r

/-- What is found at a place of a text: how much it takes, and what it says. -/
inductive Piece (α : Type) where
  | lit (c : Char)
  | hit (raw : List Char) (a : α)

def Piece.raw {α : Type} : Piece α → List Char
  | .lit c => [c]
  | .hit r _ => r

/-- The text cut into characters and what `find` finds, looking from the
left; a find that takes nothing is not one. -/
def scan {α : Type} (find : List Char → Option (Nat × α)) :
    Nat → List Char → List (Piece α)
  | 0, l => l.map Piece.lit
  | _ + 1, [] => []
  | f + 1, c :: cs =>
    match find (c :: cs) with
    | some (k, a) =>
      if 0 < k ∧ k ≤ cs.length + 1 then
        .hit ((c :: cs).take k) a :: scan find f ((c :: cs).drop k)
      else .lit c :: scan find f cs
    | none => .lit c :: scan find f cs

/-- L7: nothing is lost or added when a text is cut. -/
theorem scan_raw {α : Type} (find : List Char → Option (Nat × α)) :
    ∀ (f : Nat) (l : List Char), ((scan find f l).map Piece.raw).flatten = l := by
  intro f
  induction f with
  | zero =>
    intro l
    simp only [scan, List.map_map]
    induction l with
    | nil => simp
    | cons x xs ih => simpa [Function.comp_def, Piece.raw] using ih
  | succ f ih =>
    intro l
    cases l with
    | nil => simp [scan]
    | cons c cs =>
      simp only [scan]
      split
      · rename_i k a hk
        split
        · simp only [List.map_cons, List.flatten_cons, Piece.raw]
          rw [ih]; simp
        · simp only [List.map_cons, List.flatten_cons, Piece.raw]
          rw [ih]; simp
      · simp only [List.map_cons, List.flatten_cons, Piece.raw]
        rw [ih]; simp

def rewrite {α : Type} (find : List Char → Option (Nat × α))
    (render : α → List Char) (l : List Char) : List Char :=
  ((scan find l.length l).map fun p =>
    match p with
    | .lit c => [c]
    | .hit _ a => render a).flatten

def hitsOf {α : Type} (find : List Char → Option (Nat × α)) (l : List Char) : List α :=
  (scan find l.length l).filterMap fun p =>
    match p with
    | .hit _ a => some a
    | .lit _ => none

/-- `assumption N` at the start of a text. -/
def factFind (cs : List Char) : Option (Nat × Nat) :=
  if "assumption ".toList.isPrefixOf cs then
    let ds := (cs.drop 11).takeWhile isDigit
    if ds.isEmpty then none else some (11 + ds.length, (s2n ds).toNat)
  else none

/-- `[1, -1] ∈` at the start of a text, with the numbers. -/
def vecChar (c : Char) : Bool := c == '-' || isDigit c || c == ',' || c == ' '

def vecFind (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | '[' :: r =>
    let run := r.takeWhile vecChar
    if !run.isEmpty && (r.drop run.length).take 3 == [']', ' ', '∈'] then
      some (1 + run.length + 3, run)
    else none
  | _ => none

/-- The numbers of a vector. -/
def vecNumbers (run : List Char) : List Int :=
  ((String.ofList run).splitOn ", ").map fun w => s2n w.toList

/-- L5: a vector written over the atoms. -/
def vectors (names : List String) (line : String) : String :=
  String.ofList (rewrite vecFind
    (fun run => (linear (vecNumbers run) names 0 ++ " ∈").toList) line.toList)

/-- L7: `assumption N` written as the fact it names, and the numbers. -/
def factsOf (ok : Char → Bool) (line : String) : String × List Nat :=
  (String.ofList (rewrite factFind
    (fun n => ("fact " ++ number ok (n + 1)).toList) line.toList),
   hitsOf factFind line.toList)

/-- L7: the numbers named are those found, in the order they are found. -/
theorem facts_named (ok : Char → Bool) (line : String) :
    (factsOf ok line).2 = hitsOf factFind line.toList := rfl

/-- The items of a constraint of Lean: `5 + -1 * x1 + 1 * x2 ≥ 0`. -/
def parseItem (t : String) : Item :=
  match t.splitOn " * x" with
  | [a, b] =>
    let ac := a.toList
    let bc := b.toList
    let aOk := match ac with
      | '-' :: r => !r.isEmpty && r.all isDigit
      | r => !r.isEmpty && r.all isDigit
    if aOk && !bc.isEmpty && bc.all isDigit then .coef (s2n ac) (s2n bc).toNat
    else .const (s2n t.toList)
  | _ => .const (s2n t.toList)

/-- A constraint over the names of the atoms, or nothing for what is not one. -/
def constraint (text : String) (names : List String) : Option String :=
  let cs := text.toList
  let n := cs.length
  if 4 ≤ n && ((cs.drop (n - 4) == [' ', '≥', ' ', '0']) ||
      (cs.drop (n - 4) == [' ', '=', ' ', '0'])) then
    let rel := cs[n - 3]!
    let items := ((String.ofList (cs.take (n - 4))).splitOn " + ").map parseItem
    let r := readItems names.length items
    some (linear r.1 names r.2 ++ " " ++ String.singleton rel ++ " 0")
  else none

/-! ## The facts of a justification, once each, in order -/

def ins (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms => if n < m then n :: m :: ms else if n = m then m :: ms else m :: ins n ms

/-- The numbers sorted, once each. -/
def isort (l : List Nat) : List Nat := l.foldr ins []

theorem mem_ins (n x : Nat) : ∀ l : List Nat, x ∈ ins n l ↔ x = n ∨ x ∈ l := by
  intro l
  induction l with
  | nil => simp [ins]
  | cons m ms ih =>
    simp only [ins]
    split
    · simp
    · split
      · rename_i h1 h2; subst h2; simp
      · simp [ih, or_left_comm]

theorem ins_sorted (n : Nat) :
    ∀ l : List Nat, List.Pairwise (· < ·) l → List.Pairwise (· < ·) (ins n l) := by
  intro l
  induction l with
  | nil => intro _; simp [ins]
  | cons m ms ih =>
    intro h
    obtain ⟨hm, hms⟩ := List.pairwise_cons.mp h
    simp only [ins]
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans hlt (hm y hy)
    · split
      · exact h
      · rename_i h1 h2
        refine List.pairwise_cons.mpr ⟨?_, ih hms⟩
        intro y hy
        rcases (mem_ins n y ms).mp hy with rfl | hy
        · omega
        · exact hm y hy

/-- L7: once each, in order. -/
theorem isort_sorted (l : List Nat) : List.Pairwise (· < ·) (isort l) := by
  induction l with
  | nil => simp [isort]
  | cons x xs ih =>
    unfold isort at *
    simp only [List.foldr_cons]
    exact ins_sorted x _ ih

/-- L7: and every number named is there. -/
theorem mem_isort (l : List Nat) (x : Nat) : x ∈ isort l ↔ x ∈ l := by
  induction l with
  | nil => simp [isort]
  | cons y ys ih =>
    unfold isort at *
    simp [mem_ins, ih]

/-! ## The levels of a trace -/

/-- A level of the trace: the column its lines start at, and how many facts
there were when it began. -/
structure Lv where
  col : Nat
  len : Nat

/-- Leave every level deeper than the column `c`, forgetting what it added. -/
def settle (c : Nat) : List Lv → List String → List Lv × List String
  | [], f => ([], f)
  | l :: ls, f => if c < l.col then settle c ls (f.take l.len) else (l :: ls, f)

/-- A line at the column `c`: the levels it leaves are left, and when it is
deeper than the one it is in, it begins a new level. -/
def enter (c : Nat) (stack : List Lv) (facts : List String) : List Lv × List String :=
  let r := settle c stack facts
  match r.1 with
  | l :: _ => if l.col < c then (⟨c, r.2.length⟩ :: r.1, r.2) else r
  | [] => ([⟨c, r.2.length⟩], r.2)

def Sorted (st : List Lv) : Prop := List.Pairwise (fun a b => b.col < a.col) st

/-- L8: what is left is a prefix of the facts. -/
theorem settle_prefix (c : Nat) : ∀ (st : List Lv) (f : List String),
    (settle c st f).2 <+: f := by
  intro st
  induction st with
  | nil => intro f; simp [settle]
  | cons l ls ih =>
    intro f
    simp only [settle]
    split
    · exact (ih _).trans (List.take_prefix _ _)
    · exact List.prefix_refl _

/-- L8: the levels stay in order. -/
theorem settle_sorted (c : Nat) : ∀ (st : List Lv) (f : List String), Sorted st →
    Sorted (settle c st f).1 := by
  intro st
  induction st with
  | nil => intro f h; simp [settle, Sorted]
  | cons l ls ih =>
    intro f h
    simp only [settle]
    split
    · exact ih _ (List.Pairwise.of_cons h)
    · exact h

/-- L8: the top level left is not deeper than the line. -/
theorem settle_head (c : Nat) : ∀ (st : List Lv) (f : List String),
    ∀ l ∈ (settle c st f).1.head?, ¬ c < l.col := by
  intro st
  induction st with
  | nil => intro f l hl; simp [settle] at hl
  | cons l ls ih =>
    intro f x hx
    simp only [settle] at hx
    split at hx
    · exact ih _ x hx
    · rename_i h
      simp at hx
      subst hx
      exact h

/-- L8: a line deeper than the top level begins a level that remembers how
many facts there were. -/
theorem enter_deeper (c : Nat) (l : Lv) (ls : List Lv) (f : List String)
    (h : l.col < c) :
    enter c (l :: ls) f = (⟨c, f.length⟩ :: l :: ls, f) := by
  unfold enter settle
  simp [Nat.not_lt.mpr (Nat.le_of_lt h), h]

/-- L8: a line shallower than the level a case began leaves it, and the facts
it added are forgotten, when the level below is not deeper than the line. -/
theorem settle_leaves (c : Nat) (n d : Nat) (rest : List Lv) (f : List String)
    (hc : c < d) (hr : ∀ l ∈ rest.head?, ¬ c < l.col) :
    settle c (⟨d, n⟩ :: rest) f = (rest, f.take n) := by
  simp only [settle, hc, ite_true]
  cases rest with
  | nil => simp [settle]
  | cons l ls =>
    have := hr l (by simp)
    simp [settle, this]

/-- L8: what a case adds to the facts is forgotten when the case ends: a line
that begins a case, the facts the case adds, a line at the column of the
level the case began in -- the facts are those there were. -/
theorem case_forgotten (c1 c2 : Nat) (l : Lv) (ls : List Lv) (f g : List String)
    (hl : l.col ≤ c1) (h12 : c1 < c2) :
    let e := enter c2 (l :: ls) f
    (enter c1 e.1 (e.2 ++ g)).2 = f := by
  have hlc : l.col < c2 := Nat.lt_of_le_of_lt hl h12
  simp only [enter_deeper c2 l ls f hlc]
  unfold enter
  rw [settle_leaves c1 f.length c2 (l :: ls) (f ++ g) h12 (by
    intro x hx
    simp at hx
    subst hx
    omega)]
  simp only
  cases ls with
  | nil =>
    by_cases hlt : l.col < c1 <;> simp [hlt]
  | cons x xs =>
    by_cases hlt : l.col < c1 <;> simp [hlt]



/-! ## The trace of an `omega` -/

/-- A goal's line that goes on from the one before it: indented. -/
def contSpace (l : String) : Bool := l.startsWith " " || l.startsWith "\t"

/-- The lines of Lean's trace: a line starting `[omega]` and those that go on
from it. -/
def contOmega (l : String) : Bool := !((trim l).startsWith "[omega]")

/-- A text is somewhere in another. -/
def hasSub (sub : List Char) : List Char → Bool
  | [] => sub.isEmpty
  | c :: cs => sub.isPrefixOf (c :: cs) || hasSub sub cs

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- The lines that go on from a line, as one text. -/
def gather (more : List String) : String :=
  let j := " ".intercalate (more.map trim)
  if j.isEmpty then "" else " " ++ j

/-- A list of atoms Lean broke over lines is read whole. -/
def joinAtoms : String → List String → String
  | text, rest =>
    if text.endsWith "]" then text
    else match rest with
      | [] => text
      | l :: ls => joinAtoms (text ++ " " ++ trim l) ls

/-- The atoms of the first line that has them. -/
def atomsOf : List String → Option (List String)
  | [] => none
  | l :: ls =>
    if (trim l).startsWith "Atoms: [" then
      let text := joinAtoms (trim l) ls
      if text.endsWith "]" then
        let inner := text.toList.drop 8
        some ((splitTop (inner.take (inner.length - 1))).map String.ofList)
      else none
    else atomsOf ls

/-- Names short enough to write in every line stand for themselves. -/
def plainAtoms (atoms : List String) : Bool :=
  atoms.all fun a => a.length ≤ 12 && !a.toList.contains ' '

def namesOf (atoms : List String) : List String :=
  if plainAtoms atoms then atoms
  else (List.range atoms.length).map fun i => s!"x{i + 1}"

/-- The line of a fact: its number and its constraint over the names. -/
def listFact (ok : Char → Bool) (pad : String) (facts names : List String)
    (n : Nat) : String :=
  pad ++ number ok (n + 1) ++ " " ++
    (match facts[n]? with
     | some t => (constraint t names).getD "?"
     | none => "?")

/-- L7: the facts listed above a justification: one line for each named, in order. -/
def listFacts (ok : Char → Bool) (pad : String) (facts names : List String)
    (used : List Nat) : List String :=
  (isort used).map (listFact ok pad facts names)

theorem listFacts_length (ok : Char → Bool) (pad : String) (facts names : List String)
    (used : List Nat) :
    (listFacts ok pad facts names used).length = (isort used).length := by
  simp [listFacts]

structure St where
  facts : List String := []
  atoms : List String := []
  shown : List String := []
  stack : List Lv := []
  out : List String := []

/-- What a justification says: the atoms (once), the facts it names, and the
combination, each line written over the names. -/
def justify (ok : Char → Bool) (st : St) (col : Nat) (body : List String) : St :=
  let names := namesOf st.atoms
  let margin := (body.map leading).foldl min 99
  let rows := body.map fun line =>
    factsOf ok (vectors names ("  " ++ trimRight (String.ofList (line.toList.drop margin))))
  let used := rows.flatMap Prod.snd
  let pad := spaces col
  let legend :=
    if st.atoms == st.shown then []
    else if plainAtoms st.atoms then [pad ++ "Atoms  " ++ ", ".intercalate st.atoms]
    else (pad ++ "Atoms") ::
      (names.zip st.atoms).map fun p => pad ++ "  " ++ p.1 ++ " = " ++ p.2
  { st with
    shown := st.atoms
    out := st.out ++ legend ++ listFacts ok pad st.facts names used ++
      [pad ++ "Impossible:"] ++ rows.map fun r => pad ++ r.1 }

/-- A line of the trace is at a level: those it leaves are left, and the
facts they added are forgotten. -/
def levels (text : String) (col : Nat) (st : St) : St :=
  if text.startsWith "[omega]" then
    let r := enter col st.stack st.facts
    { st with stack := r.1, facts := r.2 }
  else st

/-- What the head of a record says. -/
def dispatch (ok : Char → Bool) (text : String) (col : Nat) (more : List String)
    (st : St) : St :=
  if text.startsWith "[omega] analyzing " then
    { facts := [], atoms := [], shown := [], stack := [⟨col, 0⟩],
      out := if st.out.isEmpty then st.out else st.out ++ [""] }
  else if text.startsWith "[omega] Adding proof of " then
    { st with facts := st.facts ++ [String.ofList (text.toList.drop 24)] }
  else if text.startsWith "[omega] Case splitting on " then st
  else if text.startsWith "[omega] " &&
      hasSub "Assuming fact:".toList (text.toList.drop 8) then
    { st with out := st.out ++ [spaces col ++ "case" ++ gather more] }
  else if text.startsWith "[omega] Justification:" then justify ok st col more
  else st

/-- What the lines that go on from the head say of the atoms. -/
def withAtoms (more : List String) (st : St) : St :=
  match atomsOf more with
  | some a => { st with atoms := a }
  | none => st

/-- One record of the trace: a head and what goes on from it. -/
def step (ok : Char → Bool) (st : St) (g : List String) : St :=
  match g with
  | [] => st
  | raw :: more =>
    let text := trim raw
    let col := leading raw
    withAtoms more (dispatch ok text col more (levels text col st))

/-- What an `omega` did, from Lean's trace, or nothing. -/
def omegaText (ok : Char → Bool) (trace : String) : Option String :=
  let st := (groups contOmega (trace.splitOn "\n")).foldl (step ok) {}
  if st.out.isEmpty then none else some ("\n".intercalate st.out ++ "\n")

/-- L7: what was written is never rewritten: a justification only adds lines. -/
theorem justify_out_prefix (ok : Char → Bool) (st : St) (col : Nat) (body : List String) :
    st.out <+: (justify ok st col body).out := by
  unfold justify
  simp only
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  exact List.prefix_append _ _

theorem levels_out (text : String) (col : Nat) (st : St) :
    (levels text col st).out = st.out := by
  unfold levels
  split <;> rfl

theorem withAtoms_out (more : List String) (st : St) :
    (withAtoms more st).out = st.out := by
  unfold withAtoms
  split <;> rfl

theorem dispatch_out_prefix (ok : Char → Bool) (text : String) (col : Nat)
    (more : List String) (st : St) :
    st.out <+: (dispatch ok text col more st).out := by
  unfold dispatch
  split
  · simp only
    split <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _
  · split
    · exact List.prefix_refl _
    · split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_append _ _
        · split
          · exact justify_out_prefix ok st col more
          · exact List.prefix_refl _

/-- L7: what the window said of a trace is never taken back by what follows. -/
theorem step_out_prefix (ok : Char → Bool) (st : St) (g : List String) :
    st.out <+: (step ok st g).out := by
  unfold step
  split
  · exact List.prefix_refl _
  · rename_i raw more
    simp only [withAtoms_out]
    have h := dispatch_out_prefix ok (trim raw) (leading raw) more
      (levels (trim raw) (leading raw) st)
    rw [levels_out] at h
    exact h



/-! ## The sections of a tactic -/

/-- What the window says of a tactic, a section or a line. -/
inductive Part
  | prove | before | steps | suggestion | after | next | note | failed
  deriving DecidableEq, Repr

open Tuned.LeanLens in
/-- L9: the parts of a tactic, in order, given whether it is `above` the
cursor, what of it may be shown, what it says of the goals, and whether there
are steps of a `rw` and words of Lean for it.  A tactic Lean has not read is
a line; one that changed or failed, its goals before and a line. -/
def layout (above : Bool) (st : After) (res : Result) (steps said : Bool) :
    List Part :=
  if st == .unread then [.note]
  else if above && st == .goals then
    .next :: (if said then [.suggestion] else [])
  else
    (if st == .goals && res == .hidden then .prove else .before) ::
    (match st with
     | .stale => [.note]
     | .failed => [.failed]
     | _ =>
       let sug := if said then [Part.suggestion] else []
       let stp := if steps then [Part.steps] else []
       match res with
       | .hidden => stp ++ sug
       | .same => .note :: sug
       | .changed => stp ++ sug ++ [.after])

/-- How far down the window a part is. -/
def rank : Part → Nat
  | .prove => 0 | .before => 0 | .next => 0
  | .steps => 1 | .note => 1 | .failed => 1
  | .suggestion => 2
  | .after => 3

open Tuned.LeanLens in
/-- L9: in order. -/
theorem layout_ordered (above : Bool) (st : After) (res : Result) (steps said : Bool) :
    (layout above st res steps said).Pairwise (fun a b => rank a ≤ rank b) := by
  cases above <;> cases st <;> cases res <;> cases steps <;> cases said <;>
    simp [layout, rank]

open Tuned.LeanLens in
/-- L9: each at most once. -/
theorem layout_nodup (above : Bool) (st : After) (res : Result) (steps said : Bool) :
    (layout above st res steps said).Nodup := by
  cases above <;> cases st <;> cases res <;> cases steps <;> cases said <;>
    simp [layout]

open Tuned.LeanLens in
/-- L9: what Lean says is shown only where the goals are known. -/
theorem layout_suggestion_needs_goals (above : Bool) (st : After) (res : Result)
    (steps said : Bool) (h : Part.suggestion ∈ layout above st res steps said) :
    st = .goals ∧ said = true := by
  cases above <;> cases st <;> cases res <;> cases steps <;> cases said <;>
    simp_all [layout]

open Tuned.LeanLens in
/-- L9: so are the goals after, and only for a tactic that changed them. -/
theorem layout_after_needs_change (above : Bool) (st : After) (res : Result)
    (steps said : Bool) (h : Part.after ∈ layout above st res steps said) :
    st = .goals ∧ res = .changed := by
  cases above <;> cases st <;> cases res <;> cases steps <;> cases said <;>
    simp_all [layout]

open Tuned.LeanLens in
/-- L9: a tactic Lean has not read is a line, one that changed or failed is
its goals before and a line. -/
theorem layout_unread_stale_failed (above : Bool) (res : Result) (steps said : Bool) :
    layout above .unread res steps said = [.note] ∧
    layout above .stale res steps said = [.before, .note] ∧
    layout above .failed res steps said = [.before, .failed] := by
  cases above <;> cases res <;> cases steps <;> cases said <;>
    simp [layout]

end Tuned.LeanLensOmega
