/-
# Wrapping an index: `tuned-completion--move` and `tuned-panel--step`

Both features pick the next item with the same formula:

```elisp
;; tuned-completion.el
(defun tuned-completion--move (delta)
  ...
  (index (mod (+ (plist-get session :index) delta) count)))
```

```elisp
;; tuned-panel.el
(defun tuned-panel--step (n)
  ...
  (nth (mod (+ index n) (length tabs)) tabs))
```

In `tuned-completion--move` `delta` is `+1` or `-1`, so the sum can be
negative; Emacs Lisp's `mod` returns a non-negative result for a positive
divisor, which is Lean's `Int.emod`.  The model proves:

* the result is always in `[0, count)`, so the subsequent `nth` is safe;
* moving by `-1` from 0 wraps to `count - 1`, and moving by `+1` from
  `count - 1` wraps to 0;
* two moves compose as one move with the sum of the deltas.

The callers guard the zero case (`(when (> count 0) ...)` in
`tuned-completion--start`, `(when tabs ...)` in `tuned-panel--step`);
without that guard, Elisp's `mod` would signal a division by zero.
-/

namespace Tuned.WrapIndex

/-- `(mod i n)`, with `Int` so negative deltas are represented exactly. -/
def wrap (i : Int) (n : Nat) : Int :=
  i % (n : Int)

/-- The result of a wrap is a valid list index. -/
theorem wrap_bounds {n : Nat} (hn : 0 < n) (i : Int) :
    0 ≤ wrap i n ∧ wrap i n < (n : Int) := by
  unfold wrap
  constructor
  · exact Int.emod_nonneg i (by omega)
  · exact Int.emod_lt_of_pos i (by exact_mod_cast hn)

/-- One step of the completion or panel wrap. -/
def move (index delta : Int) (n : Nat) : Int :=
  wrap (index + delta) n

theorem move_bounds {n : Nat} (hn : 0 < n) (index delta : Int) :
    0 ≤ move index delta n ∧ move index delta n < (n : Int) := by
  unfold move
  exact wrap_bounds hn _

/-- Moving by zero is the identity on an in-range index. -/
theorem move_zero {n : Nat} (_hn : 0 < n) {index : Int}
    (hindex : 0 ≤ index) (hindex' : index < (n : Int)) :
    move index 0 n = index := by
  unfold move wrap
  simp only [Int.add_zero]
  exact Int.emod_eq_of_lt hindex hindex'

/-- Two moves compose: the intermediate wrap is irrelevant. -/
theorem move_compose {n : Nat} (_hn : 0 < n) (index delta₁ delta₂ : Int) :
    move (move index delta₁ n) delta₂ n = move index (delta₁ + delta₂) n := by
  unfold move wrap
  rw [Int.emod_add_emod]
  congr 1
  omega

/-- `n` moves of `+1`/`-1` accumulate; stated for the step function.  -/
def moveN (n : Nat) (delta : Int) : Nat → Int → Int
  | 0, index => index
  | k + 1, index => moveN n delta k (move index delta n)

/-- `k` moves are one move by `k * delta`, for an index that starts in
range.  The induction passes through `move_bounds`, so every intermediate
index is in range too. -/
theorem moveN_eq_move {n : Nat} (hn : 0 < n) (delta : Int) :
    ∀ (k : Nat) {index : Int}, 0 ≤ index → index < (n : Int) →
      moveN n delta k index = move index ((k : Int) * delta) n := by
  intro k
  induction k with
  | zero =>
      intro index h0 hlt
      simp only [moveN]
      have hzero : ((0 : Nat) : Int) * delta = 0 := by simp
      rw [hzero]
      exact (move_zero hn h0 hlt).symm
  | succ k ih =>
      intro index h0 hlt
      simp only [moveN]
      have hb := move_bounds hn index delta
      rw [ih hb.1 hb.2]
      rw [move_compose hn]
      congr 1
      push_cast
      rw [Int.add_mul]
      simp [Int.add_comm]

/-! ## The completion boundaries -/

/-- `delta = -1`, index 0, count 5: move to the last candidate. -/
theorem previous_from_zero : move 0 (-1) 5 = 4 := by decide

/-- `delta = +1` from the last candidate wraps to the first. -/
theorem next_from_last : move 4 1 5 = 0 := by decide

/-- A one-element list stays on its only element. -/
theorem one_element_previous : move 0 (-1) 1 = 0 := by decide
theorem one_element_next : move 0 1 1 = 0 := by decide

/-- A delta that is a multiple of the count is the identity. -/
theorem full_turn : move 3 5 5 = 3 := by decide

/-- The result of any move is a valid index, including negative deltas. -/
theorem negative_delta_in_bounds :
    0 ≤ move 0 (-7) 5 ∧ move 0 (-7) 5 < (5 : Int) := by
  decide

/-- `tuned-panel--step` in the same notation. -/
def panelStep (index : Nat) (n : Int) (count : Nat) : Int :=
  move (index : Int) n count

theorem panelStep_bounds {count : Nat} (hcount : 0 < count)
    (index : Nat) (n : Int) :
    0 ≤ panelStep index n count ∧ panelStep index n count < (count : Int) := by
  unfold panelStep
  exact move_bounds hcount _ _

/-- The panel's `previous tab` is the completion's previous candidate. -/
theorem panel_previous_wraps : panelStep 0 (-1) 3 = 2 := by decide

theorem panel_next_wraps : panelStep 2 1 3 = 0 := by decide

end Tuned.WrapIndex
