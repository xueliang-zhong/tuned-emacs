/-
# The Dired preview clip: `tuned-dired-preview--clip`

```elisp
(defun tuned-dired-preview--clip (text)
  "Return the first `tuned-dired-preview-lines' lines of TEXT, bounded.
A line cut short gets an ellipsis.  A limit of 0 or less keeps nothing."
  (let* ((limit (max 0 tuned-dired-preview-lines))
         (lines (split-string text "\n"))
         (kept (seq-take lines limit)))
    (cond
     ((zerop limit) "")
     ((> (length lines) limit)
      (mapconcat #'identity
                 (append (butlast kept) (list (concat (car (last kept)) "…")))
                 "\n"))
     (t (mapconcat #'identity kept "\n")))))
```

The model keeps lines as lists of characters.  `markLast` is the same
operation as `(append (butlast kept) (list (concat (car (last kept)) "…")))`,
written recursively so the proofs do not need `last`/`butlast` arithmetic.
The properties proved here are the ones the preview relies on: at most
`limit` lines are shown, short text is unchanged, long text keeps exactly the
first `limit` lines, and only the last kept line is modified.
-/

namespace Tuned.DiredPreview

def ellipsis : Char := '…'

/-- Append the ellipsis to the last line.  This is
`butlast kept ++ [last kept ++ "…"]` for a non-empty list. -/
def markLast : List (List Char) → List (List Char)
  | [] => []
  | [last] => [last ++ [ellipsis]]
  | line :: rest => line :: markLast rest

/-- The line-level core of `tuned-dired-preview--clip`, after
`(max 0 tuned-dired-preview-lines)` and `split-string`. -/
def clip (lines : List (List Char)) (limit : Nat) : List (List Char) :=
  if limit = 0 then
    []
  else if lines.length > limit then
    markLast (lines.take limit)
  else
    lines.take limit

theorem markLast_length (lines : List (List Char)) :
    (markLast lines).length = lines.length := by
  induction lines with
  | nil => rfl
  | cons line rest ih =>
      cases rest with
      | nil => simp [markLast]
      | cons next tail =>
          simp [markLast, ih]

/-- A limit of 0 keeps nothing. -/
theorem clip_zero (lines : List (List Char)) : clip lines 0 = [] := by
  simp [clip]

/-- Short text is returned unchanged. -/
theorem clip_short {lines : List (List Char)} {limit : Nat}
    (h : lines.length ≤ limit) : clip lines limit = lines := by
  unfold clip
  by_cases h0 : limit = 0
  · subst h0
    simp at h
    simp [h]
  · simp only [h0, ite_false]
    have hnot : ¬ lines.length > limit := by omega
    simp [hnot, List.take_of_length_le h]

/-- Long text keeps exactly `limit` lines. -/
theorem clip_length_of_long {lines : List (List Char)} {limit : Nat}
    (h : limit < lines.length) (hpos : 0 < limit) :
    (clip lines limit).length = limit := by
  unfold clip
  have h0 : limit ≠ 0 := by omega
  simp only [h0, ite_false]
  have hnot : lines.length > limit := by omega
  simp only [hnot, ite_true]
  rw [markLast_length]
  rw [List.length_take]
  omega


/-- The result never has more than `limit` lines, including limit 0. -/
theorem clip_length_le (lines : List (List Char)) (limit : Nat) :
    (clip lines limit).length ≤ limit := by
  by_cases h0 : limit = 0
  · subst h0
    simp [clip_zero]
  · by_cases h : lines.length ≤ limit
    · rw [clip_short h]
      exact h
    · have hlt : limit < lines.length := by omega
      rw [clip_length_of_long hlt (by omega)]
      omega

/-- `markLast` touches only the final line. -/
theorem markLast_take_init {lines : List (List Char)} (h : 0 < lines.length) :
    (markLast lines).take (lines.length - 1) = lines.take (lines.length - 1) := by
  induction lines with
  | nil => simp at h
  | cons line rest ih =>
      cases rest with
      | nil => simp [markLast]
      | cons next tail =>
          have hlen : (line :: next :: tail).length - 1 = (next :: tail).length := by
            simp
          rw [hlen]
          simp only [markLast]
          rw [show (next :: tail).length = tail.length + 1 by simp]
          rw [List.take_succ_cons]
          congr 1
          have hrest : (next :: tail).length - 1 = tail.length := by simp
          simpa [hrest] using ih (by simp)

/-- Only the last kept line is touched; the first `limit - 1` lines are
exactly the input's first lines. -/
theorem clip_keeps_prefix {lines : List (List Char)} {limit : Nat}
    (hpos : 0 < limit) :
    (clip lines limit).take (limit - 1) = lines.take (limit - 1) := by
  unfold clip
  have h0 : limit ≠ 0 := by omega
  simp only [h0, ite_false]
  by_cases h : lines.length > limit
  · simp only [h, ite_true]
    have htake : (lines.take limit).length = limit := by
      rw [List.length_take]
      omega
    have hinit := markLast_take_init (lines := lines.take limit) (by rw [htake]; omega)
    rw [htake] at hinit
    rw [hinit]
    rw [List.take_take]
    congr 1
    omega
  · simp only [h, ite_false]
    rw [List.take_take]
    congr 1
    omega

/-- `markLast` puts the ellipsis at the end of the final line. -/
theorem markLast_getLast_ellipsis (lines : List (List Char))
    (h : lines ≠ []) :
    ∃ line, (markLast lines).getLast? = some line ∧ line.getLast? = some ellipsis := by
  induction lines with
  | nil => contradiction
  | cons line rest ih =>
      cases rest with
      | nil =>
          exact ⟨line ++ [ellipsis], by simp [markLast], by simp⟩
      | cons next tail =>
          have hne : next :: tail ≠ [] := by simp
          rcases ih hne with ⟨last, hlast, hell⟩
          refine ⟨last, ?_, hell⟩
          simp only [markLast]
          have hmark : markLast (next :: tail) ≠ [] := by
            intro hnil
            have hlen : (markLast (next :: tail)).length = 0 := by simp [hnil]
            rw [markLast_length] at hlen
            simp at hlen
          rw [List.getLast?_cons_of_ne_nil hmark, hlast]

/-- The last line of a long preview ends with the ellipsis. -/
theorem clip_last_line_has_ellipsis {lines : List (List Char)} {limit : Nat}
    (h : limit < lines.length) (hpos : 0 < limit) :
    ∃ line, (clip lines limit).getLast? = some line ∧ line.getLast? = some ellipsis := by
  unfold clip
  have h0 : limit ≠ 0 := by omega
  simp only [h0, ite_false]
  have hnot : lines.length > limit := by omega
  simp only [hnot, ite_true]
  have hne : lines.take limit ≠ [] := by
    intro he
    have hlen : (lines.take limit).length = 0 := by simp [he]
    rw [List.length_take] at hlen
    omega
  exact markLast_getLast_ellipsis _ hne

end Tuned.DiredPreview
