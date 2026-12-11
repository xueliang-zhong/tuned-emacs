/-
# `tuned-git-show--diff-path`: the path of a `diff --git a/X b/X` header

```elisp
(let* ((rest (substring first (length "diff --git ")))
       (n (/ (- (length rest) 5) 2))
       (path (and (> n 0) (substring rest 2 (+ 2 n)))))
  (and path
       (string= rest (concat "a/" path " b/" path))
       path))
```

The path is not found by searching for a space, so it may contain spaces,
`b/`, or anything else.  It is found by length: `a/X b/X` is `2 |X| + 5`
characters.  The model proves that for every non-empty `X` the function gives
back `X`, and that whatever it returns really is the path named twice.
-/

namespace Tuned.GitDiffPath

abbrev Str := List Char

/-- The header after `diff --git `. -/
def header (x : Str) : Str := "a/".toList ++ x ++ " b/".toList ++ x

/-- The path of the header, as the Lisp computes it. -/
def diffPath (rest : Str) : Option Str :=
  let n := (rest.length - 5) / 2
  let path := (rest.drop 2).take n
  if 0 < n ∧ rest = "a/".toList ++ path ++ " b/".toList ++ path then some path else none

theorem length_header (x : Str) : (header x).length = 2 * x.length + 5 := by
  simp [header]
  omega

/-- **Every non-empty path round-trips**, with spaces, `b/`, dots or anything
else in it. -/
theorem diffPath_header (x : Str) (hx : x ≠ []) : diffPath (header x) = some x := by
  have hlen : 0 < x.length := List.length_pos_iff.mpr hx
  have hn : ((header x).length - 5) / 2 = x.length := by
    rw [length_header]
    omega
  have hpath : ((header x).drop 2).take x.length = x := by
    simp [header, List.drop_append, List.take_append_of_le_length]
  unfold diffPath
  simp only [hn, hpath]
  rw [if_pos]
  exact ⟨hlen, rfl⟩

/-- What is returned is always the path named twice. -/
theorem diffPath_sound (rest p : Str) (h : diffPath rest = some p) :
    rest = header p ∧ p ≠ [] := by
  unfold diffPath at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hn, hrest⟩ := hc
    have hp := Option.some.inj h
    rw [hp] at hrest
    refine ⟨hrest, ?_⟩
    intro hnil
    subst hnil
    have hl : rest.length = 5 := by rw [hrest]; simp
    omega
  · simp at h

/-- A rename's `a/old b/new` header names no single path. -/
theorem different_names_give_none :
    diffPath "a/x b/y".toList = none := by
  decide

/-- The empty path (`a/ b/`) is refused. -/
theorem empty_path_is_refused : diffPath "a/ b/".toList = none := by
  decide

end Tuned.GitDiffPath
