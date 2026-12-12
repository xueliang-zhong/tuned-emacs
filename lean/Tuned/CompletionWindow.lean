/-
# `tuned-completion--show`: which rows of the menu are drawn

```elisp
(let* ((height (min tuned-completion-menu-height count))
       (first (max 0 (min (- index (/ height 2)) (- count height)))))
  (dotimes (offset height)
    (let* ((i (+ first offset)) (selected (= i index))) ...)))
```

The menu draws `height` rows starting at `first`.  What the user needs: every
drawn row is a real candidate (`0 ≤ first` and `first + height ≤ count`), and
the selected candidate is among the drawn rows (`first ≤ index < first +
height`), at the first row, the last row, and with a list shorter than the
menu.
-/

namespace Tuned.CompletionWindow

/-- `(max 0 (min (- index (/ height 2)) (- count height)))`. -/
def firstRow (index height count : Int) : Int :=
  max 0 (min (index - height / 2) (count - height))

/-- `(min tuned-completion-menu-height count)`. -/
def menuRows (menuHeight count : Int) : Int := min menuHeight count

/-- Every drawn row exists. -/
theorem rows_in_range (index menuHeight count : Int) (_hc : 0 < count)
    (_hm : 0 < menuHeight) :
    0 ≤ firstRow index (menuRows menuHeight count) count ∧
      firstRow index (menuRows menuHeight count) count + menuRows menuHeight count ≤ count := by
  simp only [firstRow, menuRows]
  omega

/-- The selected candidate is drawn, wherever it is. -/
theorem selected_is_drawn (index menuHeight count : Int) (_hi : 0 ≤ index)
    (_hlt : index < count) (_hm : 0 < menuHeight) :
    firstRow index (menuRows menuHeight count) count ≤ index ∧
      index < firstRow index (menuRows menuHeight count) count + menuRows menuHeight count := by
  simp only [firstRow, menuRows]
  omega

/-- A list that fits in the menu is drawn from its first row. -/
theorem short_list_starts_at_zero (index menuHeight count : Int) (_hi : 0 ≤ index)
    (_hlt : index < count) (hfit : count ≤ menuHeight) :
    firstRow index (menuRows menuHeight count) count = 0 := by
  simp only [firstRow, menuRows]
  omega

/-- Selecting the first candidate draws from the top. -/
theorem first_candidate_at_top (menuHeight count : Int) (hc : 0 < count)
    (hm : 0 < menuHeight) :
    firstRow 0 (menuRows menuHeight count) count = 0 := by
  simp only [firstRow, menuRows]
  omega

/-- Selecting the last candidate draws the last full page. -/
theorem last_candidate_at_bottom (menuHeight count : Int) (hc : 0 < count)
    (hm : 0 < menuHeight) :
    firstRow (count - 1) (menuRows menuHeight count) count + menuRows menuHeight count = count := by
  simp only [firstRow, menuRows]
  omega

/-- Moving the selection down by one moves the window by at most one row, so
the list scrolls smoothly and never jumps. -/
theorem scroll_step_at_most_one (index menuHeight count : Int) (_hi : 0 ≤ index)
    (_hlt : index + 1 < count) (_hm : 0 < menuHeight) :
    firstRow (index + 1) (menuRows menuHeight count) count
        - firstRow index (menuRows menuHeight count) count ≤ 1 ∧
      0 ≤ firstRow (index + 1) (menuRows menuHeight count) count
        - firstRow index (menuRows menuHeight count) count := by
  simp only [firstRow, menuRows]
  omega

end Tuned.CompletionWindow
