/-
# `tuned-early--filter-load-path`

`load` tries every directory of `load-path` for a file.  Emacs 31 can ask a
function to shorten the list first.  Ours drops a directory only when it is
one that does not change during a session (Emacs's own Lisp, an installed
package) and its cached listing lacks the file; every other directory stays.

The property: the first directory holding the file is the same with and
without the filter.
-/

namespace Tuned.LoadPathFilter

variable {Dir : Type}

/-- `stable d`: the listing of `d` does not change.  `listed d`: the cached
listing of `d` has the file. -/
def filter (stable listed : Dir → Bool) (path : List Dir) : List Dir :=
  path.filter fun d => !stable d || listed d

/-- **`load` finds the same directory**, provided the cached listing of a
stable directory that holds the file says so. -/
theorem finds_the_same (stable listed present : Dir → Bool) (path : List Dir)
    (honest : ∀ d ∈ path, stable d = true → present d = true → listed d = true) :
    (filter stable listed path).find? present = path.find? present := by
  unfold filter
  induction path with
  | nil => rfl
  | cons d rest ih =>
      have hrest : ∀ e ∈ rest, stable e = true → present e = true → listed e = true :=
        fun e he => honest e (by simp [he])
      cases keep : (!stable d || listed d) with
      | true =>
          rw [List.filter_cons_of_pos (by simpa using keep)]
          cases hp : present d with
          | true => simp [hp]
          | false => simp [hp, ih hrest]
      | false =>
          have absent : present d = false := by
            simp at keep
            cases hp : present d with
            | false => rfl
            | true =>
                have := honest d (by simp) keep.1 hp
                rw [keep.2] at this
                cases this
          rw [List.filter_cons_of_neg (by simpa using keep)]
          simp [absent, ih hrest]

/-- A directory that can change is never dropped, whatever the cache says. -/
theorem keeps_changing_directories (stable listed : Dir → Bool)
    (path : List Dir) (d : Dir) (hd : d ∈ path) (changes : stable d = false) :
    d ∈ filter stable listed path := by
  simp [filter, hd, changes]

end Tuned.LoadPathFilter
