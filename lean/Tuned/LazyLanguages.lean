/-
# `tuned-languages-enable-on-first-file`: map the grammars when first needed

```elisp
(advice-add 'set-auto-mode :before #'tuned-languages--enable-for-file)
```

`tuned-languages-enable` looks up every catalog grammar, so it no longer runs
at start.  `enable`, `disable` and the first file remove the advice, and
`toggle` counts a waiting advice as on.  Every file must see the same mapping
as when `enable` ran at start.  `applied` is `tuned-languages--enabled`,
`pending` is the advice.
-/

namespace Tuned.LazyLanguages

inductive Event where
  | file
  | enable
  | disable
  | toggle

structure State where
  applied : Bool
  pending : Bool

def start : State := ⟨false, true⟩

def step (s : State) : Event → State
  | .file => if s.pending then ⟨true, false⟩ else s
  | .enable => ⟨true, false⟩
  | .disable => ⟨false, false⟩
  | .toggle => if s.applied || s.pending then ⟨false, false⟩ else ⟨true, false⟩

/-- The eager start: `enable` had run, and a file changes nothing. -/
def eagerStep (on : Bool) : Event → Bool
  | .file => on
  | .enable => true
  | .disable => false
  | .toggle => !on

def run (es : List Event) : State := es.foldl step start

def eagerRun (es : List Event) : Bool := es.foldl eagerStep true

/-- The two stay related: the same setting, and never applied while waiting. -/
def Related (s : State) (on : Bool) : Prop :=
  (s.applied || s.pending) = on ∧ ¬(s.applied = true ∧ s.pending = true)

theorem step_related {s : State} {on : Bool} (h : Related s on) (e : Event) :
    Related (step s e) (eagerStep on e) := by
  rcases s with ⟨applied, pending⟩
  cases applied <;> cases pending <;> cases on <;> cases e <;>
    simp_all [Related, step, eagerStep]

theorem run_related (es : List Event) : Related (run es) (eagerRun es) := by
  have general : ∀ (es : List Event) (s : State) (on : Bool), Related s on →
      Related (es.foldl step s) (es.foldl eagerStep on) := by
    intro es
    induction es with
    | nil => intro s on h; exact h
    | cons e es ih => intro s on h; exact ih _ _ (step_related h e)
  exact general es start true (by simp [Related, start])

/-- **Every file sees the mapping the eager start gave it**, whatever commands
came before. -/
theorem files_see_the_same_mapping (es : List Event) :
    (run (es ++ [.file])).applied = eagerRun es ∧
    (run (es ++ [.file])).pending = false := by
  have h := run_related es
  have hstep : run (es ++ [.file]) = step (run es) .file := by
    simp [run, List.foldl_append]
  rw [hstep]
  revert h
  rcases run es with ⟨applied, pending⟩
  cases applied <;> cases pending <;> simp [Related, step] <;>
    cases eagerRun es <;> simp

/-- Nothing is looked up before the first file. -/
theorem start_maps_nothing : start.applied = false := rfl

end Tuned.LazyLanguages
