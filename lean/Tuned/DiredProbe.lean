/-
# `tuned-dired--probe`: deciding between the in-process and the async listing

```elisp
(defun tuned-dired--probe (directory)
  (condition-case nil
      (when (and (not (tuned-async-windows-p))
                 (natnump tuned-dired-in-process-max-entries)
                 (> tuned-dired-in-process-max-entries 0)
                 (not (file-remote-p directory))
                 (file-directory-p directory))
        (let* ((max tuned-dired-in-process-max-entries)
               (count (length (directory-files directory nil nil nil
                                               (+ 3 max)))))
          (when (<= count (+ 2 max))
            count)))
    (error nil)))
```

`directory-files` with a COUNT stops reading after COUNT names, so a huge
folder costs `max + 3` names and no more.  The listing includes `.` and `..`,
two names that are not entries.  The probe accepts the folder when the count
is at most `max + 2`.  The model states the folder by its number `n` of real
entries and proves that this is the same as `n ≤ max`, with no off-by-one at
either end, and that the read is bounded.
-/

namespace Tuned.DiredProbe

/-- The names `directory-files` returns for a folder of `n` real entries:
every entry and the two dot names, but never more than `count`. -/
def namesRead (n count : Nat) : Nat := min (n + 2) count

/-- The count given to `directory-files`: `(+ 3 max)`. -/
def requested (max : Nat) : Nat := max + 3

/-- The probe accepts when the names read are at most `max + 2`. -/
def accepts (max n : Nat) : Bool :=
  decide (0 < max) && decide (namesRead n (requested max) ≤ max + 2)

/-- The probe accepts exactly the folders of at most `max` entries. -/
theorem accepts_iff (max n : Nat) (hmax : 0 < max) :
    accepts max n = true ↔ n ≤ max := by
  simp [accepts, namesRead, requested, hmax]
  omega

/-- A folder of exactly `max` entries is accepted. -/
theorem full_folder_accepted (max : Nat) (hmax : 0 < max) :
    accepts max max = true :=
  (accepts_iff max max hmax).2 (Nat.le_refl _)

/-- One entry more is refused. -/
theorem one_over_refused (max : Nat) (hmax : 0 < max) :
    accepts max (max + 1) = false := by
  have h := accepts_iff max (max + 1) hmax
  cases hv : accepts max (max + 1) with
  | false => rfl
  | true =>
      have := h.1 hv
      omega

/-- An empty folder, which still lists `.` and `..`, is accepted. -/
theorem empty_folder_accepted (max : Nat) (hmax : 0 < max) :
    accepts max 0 = true :=
  (accepts_iff max 0 hmax).2 (Nat.zero_le _)

/-- A limit of 0 (which the option documents as "always async") accepts
nothing, not even an empty folder. -/
theorem zero_limit_accepts_nothing (n : Nat) : accepts 0 n = false := by
  simp [accepts]

/-- The read is bounded by the limit, however big the folder is. -/
theorem read_is_bounded (max n : Nat) : namesRead n (requested max) ≤ max + 3 := by
  simp only [namesRead, requested]
  omega

/-- Acceptance is monotone in the folder size: a smaller folder than an
accepted one is accepted. -/
theorem accepts_mono (max n m : Nat) (hmax : 0 < max) (h : accepts max n = true)
    (hle : m ≤ n) : accepts max m = true := by
  rw [accepts_iff max m hmax]
  have := (accepts_iff max n hmax).1 h
  omega

end Tuned.DiredProbe
