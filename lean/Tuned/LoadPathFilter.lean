/-
# `tuned-early--filter-load-path`

`load` tries every directory of `load-path` for a file.  Emacs 31 can ask a
function to shorten the list first.  Ours drops a directory only when it is
one that does not change during a session (Emacs's own Lisp, an installed
package) and its cached listing lacks the file; every other directory stays.

The property: the first directory holding the file is the same with and
without the filter.

And `load` must finish: listing the directories loads a library of its own
(`regexp-opt`, where it is not preloaded), and that load asks the filter.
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

/-! ## Re-entry

One `load` while the filter is installed.  The filter needs a library; when
that is not loaded yet, listing loads it, and that `load` runs the filter
again if it is still installed.  `fuel` is `max-lisp-eval-depth`: the answer
is how deep the filter nested, or `none` when the depth ran out.

`guarded` is the filter removing itself while it lists. -/

def depth (guarded loaded : Bool) : Nat → Bool → Option Nat
  | 0, _ => none
  | fuel + 1, installed =>
      if !installed then some 0
      else if loaded then some 1
      else (depth guarded loaded fuel (!guarded)).map (· + 1)

/-- The first filter did not finish, whatever the depth allowed. -/
theorem unguarded_never_finishes (fuel : Nat) :
    depth false false fuel true = none := by
  induction fuel with
  | zero => rfl
  | succ n ih => simp [depth, ih]

/-- Guarded, the filter runs once, loaded or not. -/
theorem guarded_finishes (loaded : Bool) (fuel : Nat) :
    depth true loaded (fuel + 2) true = some 1 := by
  cases loaded <;> simp [depth]

end Tuned.LoadPathFilter
