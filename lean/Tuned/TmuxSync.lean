/-
# `tuned-tmux--stale-p`

Whether a buffer is read again from its file.
-/

namespace Tuned.TmuxSync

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
