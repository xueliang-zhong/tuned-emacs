/-
# What a start must not load: the native compiler and Customize

```elisp
(advice-add 'native--compile-async :override #'ignore)     ; tuned-early
(customize-set-variable 'evil-want-Y-yank-to-eol t)        ; xueliang-editing
```

The advice was meant to stop the compiler.  But `native--compile-async` is
still an autoload at that point, so the advice waits: the first call loads
`comp-run` to reach a function that then does nothing.  And
`customize-set-variable` loads Customize, in a terminal before the keys are
ready.

The models state what the change must keep:

* no call loads or runs the compiler, whatever else loads `comp-run`;
* `Y` yanks to the end of the line, in a terminal and in a window;
* a terminal start loads no Customize for it;
* the completion style keeps its typing hook.
-/

namespace Tuned.StartupLoads

/-! ## The native compiler -/

/-- What the function cell of `native--compile-async` holds. -/
inductive Cell where
  | autoload
  | ignore
  | real

/-- The candidate forms in `tuned-early`: the advice (today), `fset` to
`ignore`, or `fset` and then the advice. -/
inductive Install where
  | advice
  | fset
  | both

inductive Event where
  /-- C runs its queue through `native--compile-async`. -/
  | call
  /-- Something else requires `comp-run`; its `defun` takes the cell. -/
  | load

structure Comp where
  cell : Cell
  advised : Bool
  loaded : Bool
  compiled : Bool

def install : Install → Comp
  | .advice => ⟨.autoload, true, false, false⟩
  | .fset => ⟨.ignore, false, false, false⟩
  | .both => ⟨.ignore, true, false, false⟩

/-- Loading `comp-run` once.  A waiting advice survives the `defun`. -/
def require (s : Comp) : Comp :=
  if s.loaded then s else { s with cell := .real, loaded := true }

/-- Calling the cell as it is, its autoload resolved: the advice overrides. -/
def invoke (s : Comp) : Comp :=
  match s.advised, s.cell with
  | false, .real => { s with compiled := true }
  | _, _ => s

def step (s : Comp) : Event → Comp
  | .load => require s
  | .call =>
    match s.cell with
    | .autoload => invoke (require s)
    | _ => invoke s

def run (i : Install) (es : List Event) : Comp := es.foldl step (install i)

/-- What `both` keeps: advised, nothing compiled, never an unresolved
autoload. -/
def Quiet (s : Comp) : Prop :=
  s.advised = true ∧ s.compiled = false ∧ s.cell ≠ .autoload

theorem step_quiet {s : Comp} (h : Quiet s) (e : Event) : Quiet (step s e) := by
  rcases s with ⟨cell, advised, loaded, compiled⟩
  cases cell <;> cases advised <;> cases loaded <;> cases compiled <;> cases e <;>
    simp_all [Quiet, step, require, invoke]

theorem foldl_quiet (es : List Event) :
    ∀ s : Comp, Quiet s → Quiet (es.foldl step s) := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (step_quiet h e)

/-- **Nothing is ever compiled**, whoever loads `comp-run`, and when. -/
theorem both_never_compiles (es : List Event) : (run .both es).compiled = false :=
  (foldl_quiet es _ (by simp [Quiet, install])).2.1

/-- A call never loads the compiler: only an outside `load` can. -/
theorem both_calls_never_load (n : Nat) :
    (run .both (List.replicate n .call)).loaded = false := by
  have general : ∀ n, (List.replicate n Event.call).foldl step (install .both)
      = install .both := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, step, install, invoke] using ih
  unfold run
  rw [general]
  rfl

/-- Today: the first call loads the compiler. -/
theorem advice_loads_on_a_call : (run .advice [.call]).loaded = true := rfl

/-- `fset` alone, my first patch: once anything else loads `comp-run`, it
compiles again. -/
theorem fset_compiles_after_a_load :
    (run .fset [.load, .call]).compiled = true := rfl

/-! ## `Y` and Customize -/

inductive YEvent where
  /-- `(setq evil-want-Y-yank-to-eol t)` -/
  | setq
  /-- `(customize-set-variable 'evil-want-Y-yank-to-eol t)` -/
  | customize
  /-- Evil loads; its `defcustom` runs the setter on the value it finds. -/
  | loadEvil

structure Y where
  value : Bool
  evil : Bool
  /-- `Y` is bound to yank to the end of the line. -/
  toEol : Bool
  customizeLoaded : Bool

def fresh : Y := ⟨false, false, false, false⟩

def yStep (s : Y) : YEvent → Y
  | .setq => { s with value := true }
  | .customize =>
    { s with value := true, toEol := s.toEol || s.evil, customizeLoaded := true }
  | .loadEvil => if s.evil then s else { s with evil := true, toEol := s.value }

def yRun (es : List YEvent) : Y := es.foldl yStep fresh

/-- What `xueliang-editing-setup` is to do. -/
def editing (term : Bool) : YEvent := if term then .setq else .customize

/-- The planned start.  A terminal sets the value before Evil loads; in a
window Crafted has loaded Evil first.  The setup then runs `n` times: a
terminal runs it twice. -/
def start (term : Bool) (n : Nat) : List YEvent :=
  (if term then [.setq, .loadEvil] else [.loadEvil, .customize])
    ++ List.replicate n (editing term)

theorem repeated_setup_keeps (term : Bool) (n : Nat) :
    ∀ s : Y, s.value = true → s.evil = true → s.toEol = true →
      let t := (List.replicate n (editing term)).foldl yStep s
      t.toEol = true ∧
      t.customizeLoaded = (s.customizeLoaded || (!term && decide (0 < n))) := by
  induction n with
  | zero => intro s _ _ h; simp [h]
  | succ n ih =>
    intro s hv he ht
    rcases s with ⟨value, evil, toEol, loaded⟩
    subst hv he ht
    cases term
    · have h := ih ⟨true, true, true, true⟩ rfl rfl rfl
      simp_all [List.replicate_succ, editing, yStep]
    · have h := ih ⟨true, true, true, loaded⟩ rfl rfl rfl
      simpa [List.replicate_succ, editing, yStep] using h

/-- **`Y` yanks to the end of the line in both**, and only a window pays for
Customize. -/
theorem y_to_eol (term : Bool) (n : Nat) :
    (yRun (start term n)).toEol = true ∧
    (yRun (start term n)).customizeLoaded = !term := by
  cases term
  · have h := repeated_setup_keeps false n ⟨true, true, true, true⟩ rfl rfl rfl
    simpa [yRun, start, fresh, yStep, List.foldl_append] using h
  · have h := repeated_setup_keeps true n ⟨true, true, true, false⟩ rfl rfl rfl
    simpa [yRun, start, fresh, yStep, List.foldl_append] using h

/-- My first patch in a window: `setq` after Evil has loaded changes the
variable and not the key. -/
theorem late_setq_loses_Y : (yRun [.loadEvil, .setq]).toEol = false := rfl

/-! ## The completion style -/

/-- `prefix` is the style variable, `hook` the typing hook it needs. -/
structure Style where
  isPrefix : Bool
  mode : Bool
  hook : Bool

/-- `tuned-completion--apply-style`. -/
def apply (s : Style) : Style := { s with hook := s.mode && s.isPrefix }

def setqPrefix (s : Style) : Style := { s with isPrefix := true }
def setoptPrefix (s : Style) : Style := apply (setqPrefix s)
/-- `(tuned-completion-mode 1)`, whose body applies the style. -/
def enable (s : Style) : Style := apply { s with mode := true }

/-- **`setq` then the mode is `setopt` then the mode**, from any state. -/
theorem setq_then_enable (s : Style) :
    enable (setqPrefix s) = enable (setoptPrefix s) := rfl

theorem enable_installs_the_hook (s : Style) :
    (enable (setqPrefix s)).hook = true := rfl

/-- The order matters: with the mode on and no later `enable`, `setq` alone
installs nothing. -/
theorem setq_alone_installs_nothing :
    (setqPrefix ⟨false, true, false⟩).hook = false := rfl

end Tuned.StartupLoads
