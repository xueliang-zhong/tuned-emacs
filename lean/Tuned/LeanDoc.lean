/-
# `K` in `tuned-lean-mode`: the documentation of the syntax at point

The Lisp is `../../lisp/tuned-lean-doc.el`.

The data is a table that Lean itself writes, once for each toolchain: one row
for each syntax kind of a parser category, with the kind's first token and its
documentation.  Searching the source text instead was measured against that
table on Lean 4.36.0 and found 186 of 231 documented tactic tokens and 25 of
103 command tokens.

## Goals

* G1 `K` finds the token under point, also `#check`, `exact?` and `<;>`.
* G2 A token is never found inside a longer identifier, and the last part of
  a dotted name such as `x.max` is never taken for the global `max`.
* G3 Every documented entry of the token is shown; none is hidden.
* G4 Nothing else is shown.
* G5 Our explanation of a basic symbol comes first; then the entries of the
  kind of place point is in.
* G6 After any sequence of commands, a page that is shown answers the last
  `K` and comes from the toolchain of the file it was pressed in.
* G7 After any sequence of commands, at most one build runs for a toolchain,
  and a failed build does not stop a later one.
-/

namespace Tuned.LeanDoc

abbrev Str := List Char

/-! ## The token under point -/

/-- A character that continues a Lean identifier: Lean's own rule, so that
Greek letters and subscripts count as well. -/
def isId (c : Char) : Bool := Lean.isIdRest c

/-- The characters of `line` in `[i, j)`. -/
def slice (line : Str) (i j : Nat) : Str := (line.drop i).take (j - i)

/-- There is an identifier character at `i`. -/
def idAt (line : Str) (i : Nat) : Bool := (line[i]?).any isId

/-- `[i, j)` is a name that follows `name.`: a part of that longer name. -/
def afterDot (line : Str) (i : Nat) : Bool :=
  decide (2 ≤ i) && idAt line i && line[i - 1]? == some '.' && idAt line (i - 2)

/-- The text `[i, j)` is not cut out of a longer identifier. -/
def bounded (line : Str) (i j : Nat) : Bool :=
  !(idAt line i && decide (0 < i) && idAt line (i - 1)) &&
  !(idAt line (j - 1) && idAt line j) &&
  !afterDot line i

/-- `[i, j)` is a token of the table, covers `point` and is bounded. -/
def covers (toks : List Str) (line : Str) (point i j : Nat) : Bool :=
  decide (i ≤ point) && decide (point < j) && decide (j ≤ line.length) &&
  toks.contains (slice line i j) && bounded line i j

/-- Every span of `line`. -/
def spans (line : Str) : List (Nat × Nat) :=
  (List.range line.length).flatMap fun i =>
    (List.range (line.length + 1)).map fun j => (i, j)

def longer (a b : Nat × Nat) : Nat × Nat :=
  if b.2 - b.1 > a.2 - a.1 then b else a

/-- The longest token of the table that covers `point`. -/
def tokenAt (toks : List Str) (line : Str) (point : Nat) : Option (Nat × Nat) :=
  match (spans line).filter (fun s => covers toks line point s.1 s.2) with
  | [] => none
  | s :: rest => some (rest.foldl longer s)

theorem foldl_longer_mem (l : List (Nat × Nat)) (a : Nat × Nat) :
    l.foldl longer a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
      have h := ih (longer a b)
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with h | h
      · rw [h]; unfold longer; split <;> simp
      · simp [h]

theorem foldl_longer_max (l : List (Nat × Nat)) (a : Nat × Nat) :
    ∀ s ∈ a :: l, s.2 - s.1 ≤ (l.foldl longer a).2 - (l.foldl longer a).1 := by
  induction l generalizing a with
  | nil =>
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact Nat.le_refl _
  | cons b t ih =>
      intro s hs
      have hge : a.2 - a.1 ≤ (longer a b).2 - (longer a b).1 ∧
          b.2 - b.1 ≤ (longer a b).2 - (longer a b).1 := by
        unfold longer; split <;> omega
      have htop := ih (longer a b) (longer a b) (by simp)
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_trans hge.1 htop
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_trans hge.2 htop
      · exact ih (longer a b) s (List.mem_cons_of_mem _ hs)

theorem mem_spans {line : Str} {i j : Nat} (hi : i < line.length)
    (hj : j ≤ line.length) : (i, j) ∈ spans line := by
  simp only [spans, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, hi, j, by omega, rfl⟩

/-- **G1, G2, sound**: what is found is a table token under point. -/
theorem tokenAt_sound (toks line point s)
    (h : tokenAt toks line point = some s) :
    covers toks line point s.1 s.2 = true := by
  unfold tokenAt at h
  split at h
  · simp at h
  · rename_i a rest heq
    have hm := foldl_longer_mem rest a
    rw [← heq] at hm
    simp only [Option.some.injEq] at h
    rw [h] at hm
    exact (List.mem_filter.mp hm).2

/-- **G1, complete**: if any table token is under point, one is found, and no
other is longer. -/
theorem tokenAt_longest (toks line point i j)
    (h : covers toks line point i j = true) :
    ∃ s, tokenAt toks line point = some s ∧ j - i ≤ s.2 - s.1 := by
  have hc := h
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hm : (i, j) ∈ (spans line).filter
      (fun s => covers toks line point s.1 s.2) :=
    List.mem_filter.mpr ⟨mem_spans (by omega) (by omega), h⟩
  unfold tokenAt
  split
  · rename_i heq; rw [heq] at hm; simp at hm
  · rename_i a rest heq
    rw [heq] at hm
    exact ⟨_, rfl, foldl_longer_max rest a (i, j) hm⟩

example : tokenAt ["#check".toList] "#check x".toList 0 = some (0, 6) := by decide
example : tokenAt ["exact".toList, "exact?".toList] "exact?".toList 2 = some (0, 6) := by
  decide
example : tokenAt ["simp".toList] "simpa_x".toList 1 = none := by decide
example : tokenAt ["simp".toList] "αsimp".toList 2 = none := by decide
/-- **The longest name**: `List.range` is explained, not `List`. -/
example : tokenAt ["List".toList, "List.range".toList] "List.range n".toList 1
    = some (0, 10) := by decide
/-- The part after the dot is not a global name, the part before it is. -/
example : tokenAt ["max".toList] "x.max".toList 3 = none := by decide
example : tokenAt ["List".toList] "List.foo".toList 1 = some (0, 4) := by decide
example : tokenAt ["<;>".toList, ";".toList] "a <;> b".toList 3 = some (2, 5) := by decide

/-! ## The entries of a token -/

/-- `basic` is our explanation of a symbol or keyword that Lean gives no
documentation, `type` a documented type and `decl` any other documented
declaration. -/
inductive Cat | tactic | conv | term | command | attr | basic | type | decl
  deriving DecidableEq, Repr

structure Row where
  cat : Cat
  token : Str
  kind : String
  doc : String
  deriving DecidableEq

def wanted (tok : Str) (r : Row) : Bool := r.token == tok && r.doc != ""

/-- The documented entries of `tok`: the basic explanation, then those of
category `here`, then the others. -/
def entries (table : List Row) (tok : Str) (here : Cat) : List Row :=
  let all := table.filter (wanted tok)
  let rest := all.filter (fun r => !(r.cat == .basic))
  all.filter (·.cat == .basic) ++
    (rest.filter (·.cat == here) ++ rest.filter (fun r => !(r.cat == here)))

/-- **G3 and G4**: shown exactly when in the table, of this token and
documented. -/
theorem mem_entries (table tok here r) :
    r ∈ entries table tok here ↔ r ∈ table ∧ r.token = tok ∧ r.doc ≠ "" := by
  simp only [entries, wanted, List.mem_append, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', beq_eq_false_iff_ne]
  by_cases hb : r.cat = .basic <;> by_cases h : r.cat = here <;> simp_all

/-- **G5**: basic explanations, then this category, then the rest; none of
an earlier group follows a later one. -/
theorem basic_then_here (table tok here) :
    ∃ g a b, entries table tok here = g ++ (a ++ b) ∧
      (∀ r ∈ g, r.cat = .basic) ∧
      (∀ r ∈ a, r.cat = here ∧ r.cat ≠ .basic) ∧
      (∀ r ∈ b, r.cat ≠ here ∧ r.cat ≠ .basic) := by
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
  · intro r h; simpa using (List.mem_filter.mp h).2
  · intro r h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    exact ⟨by simpa using h2, by simpa using (List.mem_filter.mp h1).2⟩
  · intro r h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    exact ⟨by simpa using h2, by simpa using (List.mem_filter.mp h1).2⟩

/-- A documented basic explanation is what the page and the note start with. -/
theorem basic_is_first (table tok here) (r : Row) (h : r ∈ table)
    (hc : r.cat = .basic) (ht : r.token = tok) (hd : r.doc ≠ "") :
    ∃ first, (entries table tok here).head? = some first ∧ first.cat = .basic := by
  have hm : r ∈ (table.filter (wanted tok)).filter (fun r => r.cat == .basic) := by
    simp [List.mem_filter, wanted, h, hc, ht, hd]
  unfold entries
  cases hl : (table.filter (wanted tok)).filter (fun r => r.cat == .basic) with
  | nil => rw [hl] at hm; simp at hm
  | cons first more =>
      refine ⟨first, by simp [hl], ?_⟩
      have : first ∈ (table.filter (wanted tok)).filter (fun r => r.cat == .basic) := by
        rw [hl]; simp
      simpa using (List.mem_filter.mp this).2

/-! ## Pressing `K`, building the table, switching toolchains -/

abbrev Ver := Nat

structure State where
  cached : List Ver          -- toolchains whose table is on disk
  building : List Ver        -- builds that run
  waiting : Option (Ver × Str) -- the last `K` that has no answer yet
  shown : Option (Ver × Ver × Str) -- toolchain of the file, of the table, token
  asked : Option (Ver × Str) -- the last `K`
  deriving DecidableEq

def init : State := ⟨[], [], none, none, none⟩

inductive Event
  | ask                          -- `K`, before the toolchain is known
  | disk (v : Ver) (here : Bool) -- a table is found on disk, or is gone
  | press (v : Ver) (tok : Str)
  | built (v : Ver)
  | failed (v : Ver)

def step (s : State) : Event → State
  | .ask => { s with waiting := none, shown := none, asked := none }
  | .disk v here =>
      { s with cached := if here then v :: s.cached else s.cached.filter (· != v) }
  | .press v tok =>
      if v ∈ s.cached then
        { s with shown := some (v, v, tok), waiting := none, asked := some (v, tok) }
      else
        { s with building := if v ∈ s.building then s.building else v :: s.building,
                 waiting := some (v, tok), shown := none, asked := some (v, tok) }
  | .built v =>
      if v ∈ s.building then
        let s' := { s with cached := v :: s.cached, building := s.building.erase v }
        match s.waiting with
        | some (w, tok) =>
            if w = v then { s' with shown := some (v, v, tok), waiting := none } else s'
        | none => s'
      else s
  | .failed v =>
      if v ∈ s.building then
        { s with building := s.building.erase v,
                 waiting := s.waiting.filter (fun p => p.1 != v) }
      else s

def run (es : List Event) : State := es.foldl step init

structure Ok (s : State) : Prop where
  one : s.building.Nodup
  shown : ∀ f t tok, s.shown = some (f, t, tok) → f = t ∧ s.asked = some (f, tok)
  waiting : ∀ p, s.waiting = some p → s.asked = some p ∧ s.shown = none

theorem step_ok (s : State) (e : Event) (h : Ok s) : Ok (step s e) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases e with
  | ask => exact ⟨h1, by simp [step], by simp [step]⟩
  | disk v here => exact ⟨h1, h2, h3⟩
  | press v tok =>
      simp only [step]
      split
      · refine ⟨h1, ?_, by simp⟩
        intro f t k hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl, rfl⟩ := hk
        exact ⟨rfl, rfl⟩
      · refine ⟨?_, by simp, ?_⟩
        · dsimp only
          split
          · exact h1
          · rename_i hn; exact List.nodup_cons.mpr ⟨hn, h1⟩
        · intro p hp; simp_all
  | built v =>
      simp only [step]
      split
      · split
        · rename_i w tok hw
          split
          · rename_i he
            refine ⟨h1.erase _, ?_, by simp⟩
            intro f t k hk
            simp only [Option.some.injEq, Prod.mk.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            refine ⟨rfl, ?_⟩
            have := (h3 _ hw).1
            simpa [he] using this
          · exact ⟨h1.erase _, h2, h3⟩
        · exact ⟨h1.erase _, h2, h3⟩
      · exact ⟨h1, h2, h3⟩
  | failed v =>
      simp only [step]
      split
      · refine ⟨h1.erase _, h2, ?_⟩
        intro p hp
        exact h3 p (Option.filter_eq_some_iff.mp hp).1
      · exact ⟨h1, h2, h3⟩

/-- **G6 and G7** after any sequence of commands. -/
theorem run_ok (es : List Event) : Ok (run es) := by
  have : ∀ s, Ok s → Ok (es.foldl step s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (step_ok s e h)
  exact this init ⟨by simp [init], by simp [init], by simp [init]⟩

/-- **G7**, retry: a press after a failed build starts a new one. -/
theorem press_after_failure_builds (es : List Event) (v : Ver) (tok : Str)
    (hb : v ∈ (run es).building) (hc : v ∉ (run es).cached) :
    v ∈ (step (step (run es) (.failed v)) (.press v tok)).building := by
  have h := (run_ok es).one
  simp [step, hb, hc, h.mem_erase_iff]

end Tuned.LeanDoc
