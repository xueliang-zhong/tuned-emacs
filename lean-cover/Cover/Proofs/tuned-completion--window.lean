import Cover.Generated.«tuned-completion--window»

/-! What `tuned-completion--window` relies on, and what it promises. -/

namespace Cover.Lisp

/-- What a caller has to ensure: three integers.  They may be anything, even
negative or out of order. -/
def «tuned-completion--window».pre («index» «height» «count» : Val) : Prop :=
  ∃ i h c : Int, «index» = .int i ∧ «height» = .int h ∧ «count» = .int c

/-- What the function returns: the first line of the menu and its rows. -/
def «tuned-completion--window».post («index» «height» «count» : Val)
    (result : Val) : Prop :=
  ∀ i h c : Int, «index» = .int i → «height» = .int h → «count» = .int c →
    0 < h → 0 ≤ i → i < c →
    ∃ first rows : Int, result = .cons (.int first) (.int rows) ∧
      0 ≤ first ∧ first ≤ i ∧ i < first + rows ∧ first + rows ≤ c

theorem «tuned-completion--window».covered :
    «tuned-completion--window».Covered «tuned-completion--window».pre
      «tuned-completion--window».post := by
  rintro _ _ _ ⟨i, h, c, rfl, rfl, rfl⟩
  refine ⟨_, by simp only [elisp]; rfl, ?_⟩
  rintro _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ hh hi hc
  refine ⟨_, _, rfl, ?_⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

/-- The contract is not empty. -/
theorem «tuned-completion--window».example :
    ∃ «index» «height» «count»,
      «tuned-completion--window».pre «index» «height» «count» :=
  ⟨.int 0, .int 10, .int 1, 0, 10, 1, rfl, rfl, rfl⟩

/-- The menu shows the selected candidate and stays inside the list. -/
theorem «tuned-completion--window».intent_shows_the_selected_candidate
    (index height count : Nat) (hh : 0 < height) (hc : index < count) :
    ∃ first rows : Int,
      «tuned-completion--window» (.int index) (.int height) (.int count)
        = pure (.cons (.int first) (.int rows)) ∧
      0 ≤ first ∧ first ≤ index ∧ index < first + rows ∧
      first + rows ≤ count := by
  obtain ⟨v, hv, hpost⟩ := «tuned-completion--window».covered
    (.int index) (.int height) (.int count) ⟨_, _, _, rfl, rfl, rfl⟩
  obtain ⟨first, rows, rfl, h⟩ := hpost index height count rfl rfl rfl
    (by omega) (by omega) (by omega)
  exact ⟨first, rows, hv, h⟩

end Cover.Lisp
