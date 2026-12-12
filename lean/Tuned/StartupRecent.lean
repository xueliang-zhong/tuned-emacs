/-
# `tuned-home--recent-files`: the cleanup put off at start

```elisp
(defun tuned-home--recent-files ()
  (if (not tuned-home--recentf-unclean)
      (seq-take recentf-list tuned-home-recent-count)
    (let ((rest recentf-list) (count 0) files)
      (while (and rest (< count tuned-home-recent-count))
        (let* ((file (pop rest)) (full (recentf-expand-file-name file)))
          (when (and (recentf-include-p full) (recentf-keep-p full))
            (push file files)
            (setq count (1+ count)))))
      (nreverse files))))
```

Enabling `recentf-mode` used to run `recentf-cleanup`, which looks up every
saved file.  The cleanup now waits for idle time, and until then the screen
skips what it would drop.  The promise is that the screen is the same.
`keep` stands for `include-p` and `keep-p` together, `key` for the expanded
(maybe down-cased) name the cleanup compares.
-/

namespace Tuned.StartupRecent

/-- The loop: take kept entries until `n` are found. -/
def recent {α : Type} (keep : α → Bool) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      if keep x then x :: recent keep n xs else recent keep (n + 1) xs

/-- `recentf-cleanup`: keep an entry that passes and whose key is new. -/
def cleanup {α β : Type} [DecidableEq β] (keep : α → Bool) (key : α → β) :
    List β → List α → List α
  | _, [] => []
  | seen, x :: xs =>
      if keep x = true ∧ key x ∉ seen then
        x :: cleanup keep key (key x :: seen) xs
      else cleanup keep key seen xs

/-- The loop is "filter everything, then take", without looking at everything. -/
theorem recent_eq_take_filter {α : Type} (keep : α → Bool) (n : Nat) (xs : List α) :
    recent keep n xs = (xs.filter keep).take n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [recent]
  | cons x xs ih =>
      cases n with
      | zero => simp [recent]
      | succ n =>
          by_cases h : keep x = true
          · simp [recent, h, ih]
          · simp [recent, h, ih]

/-- Once `n` files are found, what comes after them is never looked at. -/
theorem recent_ignores_the_rest {α : Type} (keep : α → Bool) (n : Nat)
    (xs ys : List α) (h : (recent keep n xs).length = n) :
    recent keep n (xs ++ ys) = recent keep n xs := by
  rw [recent_eq_take_filter] at h ⊢
  rw [recent_eq_take_filter, List.filter_append, List.take_append_of_le_length]
  rw [List.length_take] at h
  omega

/-- With no two entries under one key, the cleanup is a plain filter. -/
theorem cleanup_eq_filter {α β : Type} [DecidableEq β] (keep : α → Bool) (key : α → β)
    (xs : List α) (seen : List β) (hnew : ∀ x ∈ xs, key x ∉ seen)
    (hnodup : (xs.map key).Nodup) : cleanup keep key seen xs = xs.filter keep := by
  induction xs generalizing seen with
  | nil => simp [cleanup]
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hx : key x ∉ seen := hnew x (List.mem_cons_self ..)
      have htail : ∀ y ∈ xs, key y ∉ seen :=
        fun y hy => hnew y (List.mem_cons_of_mem _ hy)
      by_cases hk : keep x = true
      · have hcons : ∀ y ∈ xs, key y ∉ key x :: seen := by
          intro y hy hmem
          rcases List.mem_cons.mp hmem with heq | hseen
          · exact hnodup.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
          · exact htail y hy hseen
        simp [cleanup, hk, hx, ih (key x :: seen) hcons hnodup.2]
      · simp [cleanup, hk, ih seen htail hnodup.2]

/-- **The screen is the same**: before the cleanup it lists exactly the first
`n` files the cleanup would have left. -/
theorem screen_is_unchanged {α β : Type} [DecidableEq β] (keep : α → Bool) (key : α → β)
    (n : Nat) (xs : List α) (hnodup : (xs.map key).Nodup) :
    recent keep n xs = (cleanup keep key [] xs).take n := by
  rw [recent_eq_take_filter,
    cleanup_eq_filter keep key xs [] (by simp) hnodup]

/-! ## When the cleanup is put off -/

/-- `recentf-auto-cleanup`: the default `mode`, `never`, or a timer. -/
inductive Setting where
  | mode
  | never
  | timer
  deriving DecidableEq

/-- `tuned-home--enable-recentf`: the setting `recentf-mode` sees, and whether
the cleanup is left to the idle timer. -/
def enable (on : Bool) (s : Setting) : Setting × Bool :=
  if on = true ∨ s ≠ .mode then (s, false) else (.never, true)

/-- Put off exactly when enabling the mode would have run it. -/
theorem put_off_iff (on : Bool) (s : Setting) :
    (enable on s).2 = true ↔ on = false ∧ s = .mode := by
  cases on <;> cases s <;> decide

/-- A setting the user chose reaches `recentf-mode` as it is. -/
theorem chosen_setting_is_kept (on : Bool) (s : Setting) (h : s ≠ .mode) :
    enable on s = (s, false) := by
  simp [enable, h]

end Tuned.StartupRecent
