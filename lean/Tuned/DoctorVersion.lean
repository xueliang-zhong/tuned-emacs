/-
# `tuned-doctor--version-string`: a version that is not there

```elisp
(defun tuned-doctor--version-string ()
  (or (and (boundp 'tuned-version) tuned-version)
      (let* (... (file (expand-file-name "VERSION" root)))
        (when (and file (file-regular-p file))
          (with-temp-buffer
            (insert-file-contents file)
            (string-trim (buffer-string)))))
      "unknown"))

(defun tuned-doctor--check-version ()
  (let ((version (tuned-doctor--version-string)))
    (if (equal version "unknown") ... fail ... ok)))
```

`or` stops at the first non-nil value, and the empty string is not nil.  A
VERSION file that is empty or only blank therefore gave `""`, which is not
`"unknown"`: the check passed with a blank version.  The model states the
candidates as `Option`s of the text: the version the profile defines and the
trimmed content of the file, if the file exists.
-/

namespace Tuned.DoctorVersion

abbrev Str := List Char

/-- `"unknown"`. -/
def unknown : Str := "unknown".toList

/-- The Lisp as it was: the first candidate that exists, even if it is empty. -/
def versionOld (defined : Option Str) (file : Option Str) : Str :=
  (defined.orElse fun _ => file).getD unknown

/-- Whether a candidate is a version: it exists and is not empty. -/
def usable (v : Option Str) : Option Str :=
  match v with
  | some s => if s = [] then none else some s
  | none => none

/-- The Lisp now: an empty text is no version. -/
def versionNew (defined file : Option Str) : Str :=
  let v := (defined.orElse fun _ => file).getD unknown
  if v = [] then unknown else v

/-- The check passes when the version is not `unknown`. -/
def passes (version : Str) : Bool := decide (version ≠ unknown)

/-- An empty VERSION file passed the check with a blank version. -/
theorem old_passes_with_a_blank_version :
    passes (versionOld none (some [])) = true ∧ versionOld none (some []) = [] := by
  decide

/-- It now reads as `unknown`, and the check fails, like a missing file. -/
theorem new_fails_on_an_empty_file :
    versionNew none (some []) = unknown ∧ passes (versionNew none (some [])) = false := by
  decide

/-- A missing file fails in both. -/
theorem missing_file_fails :
    passes (versionOld none none) = false ∧ passes (versionNew none none) = false := by
  decide

/-- **The new version is never empty.** -/
theorem new_is_never_empty (defined file : Option Str) : versionNew defined file ≠ [] := by
  unfold versionNew
  dsimp only
  by_cases hv : (defined.orElse fun _ => file).getD unknown = []
  · rw [ite_eq_left hv]; decide
  · rw [ite_eq_right hv]; exact hv

/-- The new rule agrees with the old one whenever the old one gave a real
version: only the empty text changes. -/
theorem new_agrees_when_not_empty (defined file : Option Str)
    (h : versionOld defined file ≠ []) : versionNew defined file = versionOld defined file := by
  unfold versionOld at h
  unfold versionNew versionOld
  dsimp only
  rw [ite_eq_right h]

end Tuned.DoctorVersion
