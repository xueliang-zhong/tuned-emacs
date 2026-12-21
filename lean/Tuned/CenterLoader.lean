/-!
# `tuned-spinner-draw-center`: a loader in the middle of a window

The loader is `rows` rows down and `pad` columns in.  The Lisp takes the
maximum of 0 and the difference; subtraction on `Nat` is that.
-/

namespace Tuned.CenterLoader

def pad (width text : Nat) : Nat := (width - text) / 2

def row (height : Nat) : Nat := height / 2

/-- **It fits when it can**: a text no wider than the window is not cut. -/
theorem fits (width text : Nat) (h : text ≤ width) :
    pad width text + text ≤ width := by
  unfold pad; omega

/-- **It is centred**: the blanks beside it differ by one column at most. -/
theorem centred (width text : Nat) (h : text ≤ width) :
    let right := width - text - pad width text
    pad width text ≤ right ∧ right ≤ pad width text + 1 := by
  simp only [pad]; omega

/-- A text wider than the window starts at its edge. -/
theorem wide_starts_at_edge (width text : Nat) (h : width ≤ text) :
    pad width text = 0 := by
  unfold pad; omega

/-- **It is on screen**: the row is one of the window's. -/
theorem row_on_screen (height : Nat) (h : 0 < height) : row height < height := by
  unfold row; omega

end Tuned.CenterLoader
