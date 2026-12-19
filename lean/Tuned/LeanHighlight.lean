/-
# Which words of a Lean file are colored as keywords

The Lisp is `tuned-lean--search-known` and the lists `tuned-lean--keywords`
and `tuned-lean--tactics` in `../../lisp/tuned-lean.el`.

A word is colored when it is a keyword or a tactic name.  The question is
what a word is.  A Lean name runs over letters, digits, `_ ? ! '` and the
dots between its parts: `simp_all?`, `rfl'` and `Eq.rfl` are each one name.

## Goals

* C1 Only a whole name is colored, never a part of one: not the `rename` of
  `rename_i`, nor the `rfl` of `Eq.rfl` or `h.rfl`, nor the `simp` of
  `simp.x`.
* C2 Whether a name is colored depends on the name alone, so the same word
  has the same color wherever it is: `dsimp` like `simp`, wherever it
  stands.
* C3 Every known name is colored, wherever it stands.
* C4 Nothing of the line is lost or moved in cutting it into names.
-/

namespace Tuned.LeanHighlight

/-- A character of a name part, as in Emacs's word syntax of the mode. -/
def idChar (c : Char) : Bool := c.isAlphanum || "_?!'".contains c

/-- A character of a name: its parts and the dots between them. -/
def nameChar (c : Char) : Bool := idChar c || c == '.'

/-- The line cut into runs, each of characters all names or all not. -/
def runs : List Char → List (Bool × List Char)
  | [] => []
  | c :: rest =>
      match runs rest with
      | (k, w) :: more =>
          if nameChar c = k then (k, c :: w) :: more
          else (nameChar c, [c]) :: (k, w) :: more
      | [] => [(nameChar c, [c])]

/-- **C4.** -/
theorem runs_flatten (cs : List Char) : ((runs cs).map (·.2)).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [runs]
      split
      · rename_i k w more h
        rw [h] at ih
        split <;> simp_all
      · rename_i h
        rw [h] at ih
        simp_all

/-- Every character of a run is of its kind, and no run is empty. -/
theorem runs_kind (cs : List Char) :
    ∀ r ∈ runs cs, r.2 ≠ [] ∧ ∀ c ∈ r.2, nameChar c = r.1 := by
  induction cs with
  | nil => simp [runs]
  | cons c rest ih =>
      simp only [runs]
      split
      · rename_i k w more h
        rw [h] at ih
        have hw := ih (k, w) (by simp)
        split
        · rename_i hc
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · refine ⟨by simp, ?_⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hc
            · exact hw.2 x hx
          · exact ih r (by simp [hr])
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · simp
          · exact hw
          · exact ih r (by simp [hr])
      · intro r hr
        simp at hr; subst hr; simp

/-- Two runs side by side are never of the same kind, so a name run is a
whole name: what is before and after it is not part of a name. -/
def Alternate : List (Bool × List Char) → Prop
  | a :: b :: rest => a.1 ≠ b.1 ∧ Alternate (b :: rest)
  | _ => True

theorem runs_alternate (cs : List Char) : Alternate (runs cs) := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
      simp only [runs]
      split
      · rename_i k w more h
        rw [h] at ih
        split
        · cases more with
          | nil => trivial
          | cons b more' => exact ih
        · rename_i hc
          exact ⟨hc, ih⟩
      · trivial

/-- The colored runs: names that `known` knows.  A name with a dot in it
is never a keyword. -/
def colored (known : List Char → Bool) (cs : List Char) : List (List Char) :=
  (runs cs).filterMap fun r => if r.1 && known r.2 then some r.2 else none

/-- **C1**: what is colored is a whole run of name characters. -/
theorem colored_whole (known : List Char → Bool) (cs w : List Char)
    (h : w ∈ colored known cs) :
    ∃ r ∈ runs cs, r = (true, w) ∧ w ≠ [] ∧ (∀ c ∈ w, nameChar c = true) := by
  simp only [colored, List.mem_filterMap] at h
  obtain ⟨r, hr, hs⟩ := h
  split at hs
  · rename_i hk
    cases hs
    simp only [Bool.and_eq_true] at hk
    have := runs_kind cs r hr
    refine ⟨r, hr, ?_, this.1, ?_⟩
    · cases r; simp_all
    · intro c hc; rw [this.2 c hc, hk.1]
  · cases hs

/-- **C2, C3**: a name run is colored exactly when it is known. -/
theorem colored_iff (known : List Char → Bool) (cs w : List Char)
    (hr : (true, w) ∈ runs cs) : w ∈ colored known cs ↔ known w = true := by
  constructor
  · intro h
    simp only [colored, List.mem_filterMap] at h
    obtain ⟨r, -, hs⟩ := h
    split at hs
    · rename_i hk; cases hs; simp only [Bool.and_eq_true] at hk; exact hk.2
    · cases hs
  · intro hk
    simp only [colored, List.mem_filterMap]
    exact ⟨(true, w), hr, by simp [hk]⟩

end Tuned.LeanHighlight
