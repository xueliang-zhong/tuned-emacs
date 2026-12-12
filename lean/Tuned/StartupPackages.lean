/-
# `tuned-install-missing-packages`: look before loading `package.el`

```elisp
(when (seq-remove #'tuned-package-present-p package-selected-packages)
  (require 'package)
  (tuned-install-missing-packages--run))
```

`package.el` used to be required on every start, only for `--run` to find
nothing missing.  The guard must not change what gets installed.  `installed`
is `package-installed-p`, the answer `--run` acts on; `present` is what
`tuned-package-present-p` says before `package.el` is loaded.  From Emacs 31
the two are one function; on Emacs 30 `present` is the cheaper
`package-alist` / `locate-library` check.
-/

namespace Tuned.StartupPackages

def missing {α : Type} (there : α → Bool) (selected : List α) : List α :=
  selected.filter fun p => !there p

structure Outcome (α : Type) where
  loaded : Bool
  installs : List α

/-- Always load, then install what is missing. -/
def old {α : Type} (installed : α → Bool) (selected : List α) : Outcome α :=
  ⟨true, missing installed selected⟩

/-- Load and install only when the guard finds something missing. -/
def new {α : Type} (present installed : α → Bool) (selected : List α) : Outcome α :=
  if missing present selected = [] then ⟨false, []⟩
  else ⟨true, missing installed selected⟩

/-- With nothing missing, `package.el` stays unloaded. -/
theorem nothing_missing_loads_nothing {α : Type} (present installed : α → Bool)
    (selected : List α) (h : ∀ p ∈ selected, present p = true) :
    (new present installed selected).loaded = false := by
  have : missing present selected = [] := by
    simp only [missing, List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  simp [new, this]

/-- **The same packages are installed** whenever the guard never calls a
package present that `package-installed-p` would not. -/
theorem same_installs {α : Type} (present installed : α → Bool) (selected : List α)
    (sound : ∀ p ∈ selected, present p = true → installed p = true) :
    (new present installed selected).installs = (old installed selected).installs := by
  unfold new old
  by_cases h : missing present selected = []
  · have : missing installed selected = [] := by
      simp only [missing, List.filter_eq_nil_iff] at h ⊢
      intro p hp
      have hpresent : present p = true := by simpa using h p hp
      simp [sound p hp hpresent]
    simp [h, this]
  · simp [h]

/-- The soundness condition is needed: a guard that takes a stray library for
the package skips its install. -/
theorem unsound_guard_skips_an_install :
    (new (fun _ => true) (fun _ => false) [()]).installs = [] ∧
    (old (fun _ : Unit => false) [()]).installs = [()] := by
  decide

end Tuned.StartupPackages
