/-
# `tuned-tmux--foreign-text` and `tuned-tmux--stale-p`

Two decisions about what comes in from outside Emacs: whether the clipboard
holds something new, and whether a buffer is read again from its file.
-/

namespace Tuned.TmuxSync

/-- `ok` is a zero exit of the paste command; `last` is our own last copy. -/
def foreign (ok : Bool) (text : List Char) (last : Option (List Char)) :
    Option (List Char) :=
  if ok && !text.isEmpty && !(last == some text) then some text else none

/-- **A paste is another program's text**: never empty, never our own copy,
never the output of a failed command, and never altered. -/
theorem foreign_iff (ok : Bool) (text out : List Char)
    (last : Option (List Char)) :
    foreign ok text last = some out ↔
      out = text ∧ ok = true ∧ text ≠ [] ∧ last ≠ some text := by
  unfold foreign
  split <;> rename_i h
  · simp at h
    constructor
    · intro e
      injection e with e
      exact ⟨e.symm, h.1.1, h.1.2, h.2⟩
    · rintro ⟨rfl, -⟩
      rfl
  · constructor
    · intro e
      cases e
    · rintro ⟨-, hok, ht, hl⟩
      exact absurd (by simp [hok, ht, hl]) h

structure Buffer where
  file : Bool
  modified : Bool
  remote : Bool
  readable : Bool
  current : Bool

def stale (b : Buffer) : Bool :=
  b.file && !b.modified && !b.remote && b.readable && !b.current

/-- **Unsaved edits are never thrown away.** -/
theorem edits_are_kept (b : Buffer) (h : b.modified = true) :
    stale b = false := by
  simp [stale, h]

end Tuned.TmuxSync
