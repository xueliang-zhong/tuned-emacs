/-
# `tuned-term-session-p`: which starts get the terminal editor

```elisp
(and (not display) (not daemon) (not batch) (not (equal switch "0"))
     (tuned-author-config-enabled-p) t)
```

`zero` is `TUNED_TERM` being exactly `"0"`; `author` is
`tuned-author-config-enabled-p`.
-/

namespace Tuned.TermSession

structure Start where
  display : Bool
  daemon : Bool
  batch : Bool
  zero : Bool
  author : Bool

def terminal (s : Start) : Bool :=
  !s.display && !s.daemon && !s.batch && !s.zero && s.author

/-- **Only an interactive text terminal of the author's profile**, not asked
for the full profile, gets the terminal editor. -/
theorem terminal_iff (s : Start) :
    terminal s = true ↔
      s.display = false ∧ s.daemon = false ∧ s.batch = false ∧
        s.zero = false ∧ s.author = true := by
  rcases s with ⟨a, b, c, d, e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [terminal]

end Tuned.TermSession
