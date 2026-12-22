import Cover.Generated.«tuned-markdown-math--find»

/-! What `tuned-markdown-math--find` relies on, and what it promises. -/

namespace Cover.Lisp

namespace MarkdownMathFind

/-- `close` is in `s` at the place `k`. -/
def Match (close s : String) (k : Nat) : Prop :=
  k + close.toList.length ≤ s.toList.length ∧
    close = String.ofList ((s.toList.take (k + close.toList.length)).drop k)

/-- What the search cuts out of `s` to compare it. -/
theorem find_piece (close s : String) (k : Nat)
    (h : k + close.toList.length ≤ s.toList.length) :
    Prim.substring (.str s) (.int ↑k) (.int (↑k + ↑close.toList.length))
      = pure (.str (String.ofList
          ((s.toList.take (k + close.toList.length)).drop k))) := by
  have hs := Prim.substring_str s ↑k (↑k + ↑close.toList.length)
    (by omega) (by omega) (by omega)
  rwa [show ((k : Int) + ↑close.toList.length).toNat
      = k + close.toList.length by omega, Int.toNat_natCast] at hs

/-- Once something is found the loop is over. -/
theorem found_done (m0 m1 m3 m4 : Val) (a : Int) :
    «tuned-markdown-math--find».bb_1 m0 m1 m3 m4 (.int a) = pure (.int a) := by
  rw [«tuned-markdown-math--find».bb_1]; simp [«tuned-markdown-math--find».bb_3]

/-- The loop ends, because the place goes up to the length of `s`.  It ends
with nothing, or with a match that is not before the place. -/
theorem loop (close s : String) (n i : Nat) (hn : s.toList.length - i ≤ n) :
    ∃ r, «tuned-markdown-math--find».bb_1 (.str close) (.str s) (.int ↑i) (.int ↑s.toList.length) .nil = pure r ∧
      (r = .nil ∨ ∃ k : Nat, r = .int ↑k ∧ i ≤ k ∧ Match close s k) := by
  induction n generalizing i with
  | zero =>
      have hi : ¬ i < s.toList.length := by omega
      refine ⟨.nil, ?_, .inl rfl⟩
      rw [«tuned-markdown-math--find».bb_1]
      simp [«tuned-markdown-math--find».bb_2, «tuned-markdown-math--find».bb_3, elisp, eq_false hi, ofBool]
  | succ n ih =>
      by_cases hi : i < s.toList.length
      · have rest : ∀ d : Nat, 0 < d → ∃ r,
            «tuned-markdown-math--find».bb_1 (.str close) (.str s) (.int (↑i + ↑d)) (.int ↑s.toList.length) .nil = pure r ∧
            (r = .nil ∨ ∃ k : Nat, r = .int ↑k ∧ i ≤ k ∧ Match close s k) := by
          intro d hd
          obtain ⟨r, h, hr⟩ := ih (i + d) (by omega)
          refine ⟨r, by simpa using h, ?_⟩
          rcases hr with hr | ⟨k, hk, hik, hm⟩
          · exact .inl hr
          · exact .inr ⟨k, hk, by omega, hm⟩
        obtain ⟨c, haref⟩ : ∃ c : Int, Prim.aref (.str s) (.int ↑i) = pure (.int c) :=
          ⟨_, Prim.aref_str s ↑i (by omega) (by omega)⟩
        -- The block both failing tests jump to.
        have step : ∃ r, «tuned-markdown-math--find».bb_6 (.str close) (.str s) (.int ↑i) (.int ↑s.toList.length) .nil = pure r ∧
            (r = .nil ∨ ∃ k : Nat, r = .int ↑k ∧ i ≤ k ∧ Match close s k) := by
          by_cases hc : c = 92
          · simpa [«tuned-markdown-math--find».bb_6, «tuned-markdown-math--find».bb_7, elisp, haref, eq_true hc, ofBool] using rest 2 (by omega)
          · simpa [«tuned-markdown-math--find».bb_6, «tuned-markdown-math--find».bb_8, elisp, haref, eq_false hc, ofBool] using rest 1 (by omega)
        rw [«tuned-markdown-math--find».bb_1]
        by_cases hfit : i + close.toList.length ≤ s.toList.length
        · have hfit' : (i : Int) + ↑close.toList.length ≤ ↑s.toList.length := by omega
          have hsub := find_piece close s i hfit
          by_cases hm : close = String.ofList ((s.toList.take (i + close.toList.length)).drop i)
          · refine ⟨.int ↑i, ?_, .inr ⟨i, rfl, Nat.le_refl i, hfit, hm⟩⟩
            simp only [«tuned-markdown-math--find».bb_2, «tuned-markdown-math--find».bb_4, «tuned-markdown-math--find».bb_5, «tuned-markdown-math--find».bb_11, elisp, eq_true hi, eq_true hfit', hsub, eq_true hm,
              found_done, Int.ofNat_lt, decide_true]
            simp [ofBool, found_done]
          · simp only [«tuned-markdown-math--find».bb_2, «tuned-markdown-math--find».bb_4, «tuned-markdown-math--find».bb_5, elisp, eq_true hi, eq_true hfit', hsub, eq_false hm,
              Int.ofNat_lt, decide_true]
            simpa [ofBool] using step
        · have hfit' : ¬ (i : Int) + ↑close.toList.length ≤ ↑s.toList.length := by omega
          simp only [«tuned-markdown-math--find».bb_2, «tuned-markdown-math--find».bb_4, elisp, eq_true hi, eq_false hfit',
            Int.ofNat_lt, decide_true]
          simpa [ofBool] using step
      · refine ⟨.nil, ?_, .inl rfl⟩
        rw [«tuned-markdown-math--find».bb_1]
        simp [«tuned-markdown-math--find».bb_2, «tuned-markdown-math--find».bb_3, elisp, eq_false hi, ofBool]

end MarkdownMathFind

open MarkdownMathFind

/-- What a caller has to ensure: two strings and a place that is not negative.
The place may be past the end. -/
def «tuned-markdown-math--find».pre («close» «s» «from» : Val) : Prop :=
  ∃ (c t : String) (i : Nat), «close» = .str c ∧ «s» = .str t ∧ «from» = .int i

/-- What the function returns: nil, or where a whole `close` is in `s`. -/
def «tuned-markdown-math--find».post («close» «s» «from» : Val) (result : Val) : Prop :=
  ∀ (c t : String) (i : Nat), «close» = .str c → «s» = .str t →
    «from» = .int i →
    result = .nil ∨ ∃ k : Nat, result = .int k ∧ i ≤ k ∧ Match c t k

theorem «tuned-markdown-math--find».covered :
    «tuned-markdown-math--find».Covered «tuned-markdown-math--find».pre
      «tuned-markdown-math--find».post := by
  rintro _ _ _ ⟨c, t, i, rfl, rfl, rfl⟩
  obtain ⟨r, h, hr⟩ := loop c t _ i (Nat.le_refl _)
  refine ⟨r, by simp [elisp, h], ?_⟩
  intro c' t' i' hc ht hi
  cases hc
  cases ht
  have : i = i' := by
    simpa [Int.ofNat_inj] using hi
  subst this
  exact hr

/-- The contract is not empty. -/
theorem «tuned-markdown-math--find».example :
    ∃ «close» «s» «from»,
      «tuned-markdown-math--find».pre «close» «s» «from» :=
  ⟨.str "$", .str "a$", .int 0, "$", "a$", 0, rfl, rfl, rfl⟩

end Cover.Lisp
