/-
# Composition: loaders, asynchronous results and the mode line under any order

Each part is a state machine whose events may arrive in any order.  A
property that holds is proved for every event list; one that does not is
given as a shortest event list that breaks it.  The models follow the Lisp as
it is now.  Where a proof found a fault that has been fixed, the old rule and
its counterexample are kept beside the new one (`SharedClock.step` and `Now`,
`Width.loaderEnd` and `Design`).  `lean/COMPOSITION.md` names the properties.
-/

namespace Tuned.Composition

/-! ## One buffer's mode-line loader: `tuned-spinner-mode-line-*`

Each feature of a buffer has its own frame timer, known by its render
function, so the slot's timer is the slot's alone. -/

namespace Loader

inductive Slot where
  | idle | waiting | shown | lingering
deriving DecidableEq, Repr

structure State where
  slot : Slot
  /-- The slot's own frame timer runs. -/
  ticking : Bool
  /-- The mode-line slot holds a frame. -/
  drawn : Bool
  /-- Another loader runs in the same buffer. -/
  other : Bool
deriving DecidableEq, Repr

def start : State := ⟨.idle, false, false, false⟩

inductive Event where
  /-- `tuned-spinner-mode-line-start` -/
  | begin
  /-- `tuned-spinner-mode-line-stop` without a text -/
  | stop
  /-- the show timer -/
  | show
  /-- the hide timer -/
  | hide
  /-- the frame limit is passed -/
  | limit
  /-- another feature starts its loader in this buffer -/
  | directStart
  /-- and stops it -/
  | directStop
deriving DecidableEq, Repr

def relabel (s : State) : State :=
  if s.ticking then { s with drawn := true } else s

/-- The slot goes, with its timer and its frame. -/
def gone (s : State) : State := ⟨.idle, false, false, s.other⟩

def step (s : State) : Event → State
  | .begin =>
      match s.slot with
      | .idle => { s with slot := .waiting }
      | .waiting => s
      | .shown => relabel s
      | .lingering => relabel { s with slot := .shown }
  | .stop =>
      match s.slot with
      | .waiting => { s with slot := .idle }
      | .shown => { s with slot := .lingering }
      | _ => s
  | .show =>
      if s.slot = .waiting then ⟨.shown, true, true, s.other⟩ else s
  | .hide => if s.slot = .lingering then gone s else s
  | .limit => if s.ticking then gone s else s
  | .directStart => { s with other := true }
  | .directStop => { s with other := false }

def run (s : State) (events : List Event) : State := events.foldl step s

/-- Shown means animating; hidden means no timer and no frame. -/
def Good (s : State) : Prop :=
  if s.slot = .shown ∨ s.slot = .lingering then
    s.ticking = true ∧ s.drawn = true
  else s.ticking = false ∧ s.drawn = false

theorem step_good (s : State) (e : Event) (h : Good s) : Good (step s e) := by
  obtain ⟨slot, ticking, drawn, other⟩ := s
  cases e <;> cases slot <;> simp_all [Good, step, relabel, gone]

/-- **S2**: in any order of starts, stops, timers, limits and other loaders,
a shown slot is drawn and animating, and a hidden one has no timer. -/
theorem run_good (events : List Event) : Good (run start events) := by
  have key : ∀ (es : List Event) s, Good s → Good (run s es) := by
    intro es
    induction es with
    | nil => intro s hs; exact hs
    | cons e rest ih => intro s hs; exact ih _ (step_good s e hs)
  exact key events start (by simp [Good, start])

/-- **S3**: from any state at all, a stop and the hide timer empty the slot. -/
theorem stop_then_hide_ends (s : State) : (run s [.stop, .hide]).slot = .idle := by
  obtain ⟨slot, ticking, drawn, other⟩ := s
  cases slot <;> simp [run, step, gone]

def direct : Event → Bool
  | .directStart => true
  | .directStop => true
  | _ => false

def view (s : State) : Slot × Bool × Bool := (s.slot, s.ticking, s.drawn)

theorem step_view (s t : State) (e : Event) (h : view s = view t) :
    view (step s e) = view (step t e) := by
  obtain ⟨slot, ticking, drawn, other⟩ := s
  obtain ⟨slot', ticking', drawn', other'⟩ := t
  simp only [view, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases e <;> cases slot <;> cases ticking <;>
    simp [view, step, relabel, gone]

/-- **Other loaders cannot be seen from the slot**: leaving their events out
changes nothing about it. -/
theorem other_loaders_do_not_matter (events : List Event) :
    view (run start events) =
      view (run start (events.filter fun e => !direct e)) := by
  have key : ∀ (es : List Event) (s t : State), view s = view t →
      view (run s es) = view (run t (es.filter fun e => !direct e)) := by
    intro es
    induction es with
    | nil => intro s t h; exact h
    | cons e rest ih =>
        intro s t h
        cases hd : direct e with
        | false =>
            simp only [List.filter_cons, hd, Bool.not_false, ite_true]
            exact ih _ _ (step_view s t e h)
        | true =>
            simp only [List.filter_cons, hd, Bool.not_true,
              Bool.false_eq_true, ite_false]
            refine ih _ t (Eq.trans ?_ h)
            cases e <;> simp [direct] at hd <;> rfl
  exact key events start start rfl

/-- Passing the frame limit takes the slot away. -/
theorem limit_ends_the_slot :
    run start [.begin, .show, .limit] = start := by decide

/-! ## Several operations in one buffer -/

structure Ops where
  pending : Nat
  loader : State

inductive OpEvent where
  | opStart
  | opEnd
  | show
  | hide

/-- `tuned-git-status--stop-spinner`: stop only when nothing is pending. -/
def guardedStep (s : Ops) : OpEvent → Ops
  | .opStart => ⟨s.pending + 1, step s.loader .begin⟩
  | .opEnd =>
      ⟨s.pending - 1,
       if s.pending - 1 = 0 then step s.loader .stop else s.loader⟩
  | .show => ⟨s.pending, step s.loader .show⟩
  | .hide => ⟨s.pending, step s.loader .hide⟩

/-- Every operation stopping the loader when it ends. -/
def unguardedStep (s : Ops) : OpEvent → Ops
  | .opEnd => ⟨s.pending - 1, step s.loader .stop⟩
  | e => guardedStep s e

def Busy (s : Ops) : Prop :=
  0 < s.pending → s.loader.slot = .waiting ∨ s.loader.slot = .shown

theorem guarded_busy_step (s : Ops) (e : OpEvent) (h : Busy s) :
    Busy (guardedStep s e) := by
  obtain ⟨pending, slot, clock, drawn⟩ := s
  intro hp
  cases e <;> cases slot <;>
    simp_all [Busy, guardedStep, step, relabel] <;>
    (try split) <;> (try simp_all) <;> omega

/-- **S1**: with the guard, work pending keeps the loader, in any order. -/
theorem guarded_busy (events : List OpEvent) :
    Busy (events.foldl guardedStep ⟨0, start⟩) := by
  have key : ∀ (es : List OpEvent) s, Busy s → Busy (es.foldl guardedStep s) := by
    intro es
    induction es with
    | nil => intro s hs; exact hs
    | cons e rest ih => intro s hs; exact ih _ (guarded_busy_step s e hs)
  exact key events _ (fun h => absurd h (Nat.lt_irrefl 0))

/-- Without it, the first operation to end takes the loader from the second. -/
theorem unguarded_drops_the_loader :
    let s := [OpEvent.opStart, .show, .opStart, .opEnd, .hide].foldl
      unguardedStep ⟨0, start⟩
    s.pending = 1 ∧ s.loader.slot = .idle := by decide

end Loader

/-! ## One clock, two features: Org Babel and `org-indent` in an Org buffer -/

namespace SharedClock

inductive Owner where
  | babel | indent
deriving DecidableEq, Repr

structure State where
  babel : Bool
  indent : Bool
  clock : Option Owner
deriving DecidableEq, Repr

inductive Event where
  | babelStart | babelEnd | indentStart | indentEnd
deriving DecidableEq, Repr

/-- With one timer a buffer, as it was: each started it only when none ran,
and stopped whatever ran. -/
def step (s : State) : Event → State
  | .babelStart => { s with babel := true, clock := s.clock.or (some .babel) }
  | .babelEnd => { s with babel := false, clock := none }
  | .indentStart => { s with indent := true, clock := s.clock.or (some .indent) }
  | .indentEnd => { s with indent := false, clock := none }

def run (events : List Event) : State := events.foldl step ⟨false, false, none⟩

/-- `org-indent` finishing stops the animation of a block still running. -/
theorem indent_end_freezes_babel :
    let s := run [.babelStart, .indentStart, .indentEnd]
    s.babel = true ∧ s.clock = none := by decide

/-- A block started while `org-indent` runs never gets its own frames. -/
theorem babel_started_during_indent_is_not_animated :
    let s := run [.indentStart, .babelStart]
    s.babel = true ∧ s.clock = some .indent := by decide

namespace Now

/-- A timer for each feature, as `tuned-spinner` keeps them now. -/
structure State where
  babel : Bool
  indent : Bool
  babelTicking : Bool
  indentTicking : Bool

def step (s : State) : Event → State
  | .babelStart => { s with babel := true, babelTicking := true }
  | .babelEnd => { s with babel := false, babelTicking := false }
  | .indentStart => { s with indent := true, indentTicking := true }
  | .indentEnd => { s with indent := false, indentTicking := false }

/-- **In any order, each feature animates exactly while it is busy.** -/
theorem each_animates_while_busy (events : List Event) :
    let s := events.foldl step ⟨false, false, false, false⟩
    s.babelTicking = s.babel ∧ s.indentTicking = s.indent := by
  have key : ∀ (es : List Event) (s : State),
      s.babelTicking = s.babel ∧ s.indentTicking = s.indent →
      (es.foldl step s).babelTicking = (es.foldl step s).babel ∧
        (es.foldl step s).indentTicking = (es.foldl step s).indent := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e rest ih =>
        intro s h
        apply ih
        cases e <;> simp [step, h.1, h.2]
  exact key events _ ⟨rfl, rfl⟩

end Now
end SharedClock

/-! ## Asynchronous results in one `:slot` of one buffer: `tuned-async` -/

namespace Results

structure State where
  /-- The number the next request gets. -/
  next : Nat
  /-- The request whose end flow may still deliver.  A process that has
  exited but whose end flow has not run is still here: `tuned-async-live-p`
  asks the task, not the process. -/
  current : Option Nat
  alive : Bool
  /-- What reached `:on-done`, newest first. -/
  delivered : List Nat

def start : State := ⟨0, none, true, []⟩

inductive Event where
  /-- a newer run in the slot, which cancels the older -/
  | request
  | cancel
  | killBuffer
  /-- the end flow of request `n`, from its sentinel or the reaper; it may
  come late, twice, or for a cancelled request -/
  | finish (n : Nat)

def step (s : State) : Event → State
  | .request =>
      if s.alive then { s with next := s.next + 1, current := some s.next } else s
  | .cancel => { s with current := none }
  | .killBuffer => { s with current := none, alive := false }
  | .finish n =>
      if s.current = some n ∧ s.alive = true then
        { s with current := none, delivered := n :: s.delivered }
      else s

def run (s : State) (events : List Event) : State := events.foldl step s

def Good (s : State) : Prop :=
  s.delivered.Pairwise (· > ·) ∧
  (∀ d ∈ s.delivered, d < s.next) ∧
  (∀ n, s.current = some n → n < s.next ∧ ∀ d ∈ s.delivered, d < n)

theorem step_good (s : State) (e : Event) (h : Good s) : Good (step s e) := by
  obtain ⟨sorted, below, current⟩ := h
  cases e with
  | request =>
      simp only [step]
      split
      · refine ⟨sorted, fun d hd => Nat.lt_succ_of_lt (below d hd), ?_⟩
        intro n hn
        cases Option.some.inj hn
        exact ⟨Nat.lt_succ_self _, below⟩
      · exact ⟨sorted, below, current⟩
  | cancel => exact ⟨sorted, below, fun n hn => nomatch hn⟩
  | killBuffer => exact ⟨sorted, below, fun n hn => nomatch hn⟩
  | finish m =>
      simp only [step]
      split
      · rename_i hm
        obtain ⟨hlt, hnew⟩ := current m hm.1
        refine ⟨List.pairwise_cons.mpr ⟨hnew, sorted⟩, ?_, fun n hn => nomatch hn⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hlt
        · exact below d hd
      · exact ⟨sorted, below, current⟩

theorem run_good (events : List Event) : Good (run start events) := by
  have key : ∀ (es : List Event) s, Good s → Good (run s es) := by
    intro es
    induction es with
    | nil => intro s hs; exact hs
    | cons e rest ih => intro s hs; exact ih _ (step_good s e hs)
  exact key events start
    ⟨List.Pairwise.nil, fun d hd => (nomatch hd), fun n hn => (nomatch hn)⟩

/-- **A2**: results arrive newest request last, each at most once, so an old
result never overwrites a newer one. -/
theorem results_never_go_back (events : List Event) :
    (run start events).delivered.Pairwise (· > ·) := (run_good events).1

theorem dead_stays_dead (events : List Event) (s : State) (h : s.alive = false) :
    (run s events).alive = false ∧ (run s events).delivered = s.delivered := by
  induction events generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons e rest ih =>
      have keep : (step s e).alive = false ∧ (step s e).delivered = s.delivered := by
        cases e <;> simp [step, h]
      have := ih (step s e) keep.1
      exact ⟨this.1, this.2.trans keep.2⟩

/-- **A1**: once the buffer is killed nothing more is delivered. -/
theorem nothing_after_kill (before after : List Event) :
    (run start (before ++ .killBuffer :: after)).delivered =
      (run start before).delivered := by
  simp only [run, List.foldl_append, List.foldl_cons]
  have := (dead_stays_dead after
    (step (before.foldl step start) .killBuffer) rfl).2
  simpa [run, step] using this

end Results

/-! ## Where the loader lands in the selected window's mode line

Columns, left to right: state block, branch, name, loader.  What starts past
the window's edge is not seen. -/

namespace Width

structure Line where
  /-- " ❶ NORMAL " -/
  block : Nat
  branch : Nat
  name : Nat
  mark : Nat
  loader : Nat
  /-- The columns of the Git icon and its space: 2, or 0 without icons. -/
  icon : Nat

def branchColumns (l : Line) (width : Nat) : Nat :=
  if l.branch = 0 ∨ width < 50 then 0
  else min l.branch (if width < 100 then 16 else 32) + 2 + l.icon

def nameColumns (l : Line) (width : Nat) : Nat :=
  1 + min l.name (max 12 (width / 2)) + l.mark

/-- The column after the loader. -/
def loaderEnd (l : Line) (width : Nat) : Nat :=
  l.block + branchColumns l width + nameColumns l width + l.loader

def LoaderSeen (l : Line) (width : Nat) : Prop := loaderEnd l width ≤ width

/-- The state block, with the window number, is first: it is always whole in
a window at least as wide as it. -/
theorem block_is_seen (l : Line) (width : Nat) (h : l.block ≤ width) :
    l.block ≤ min width (loaderEnd l width) := by
  unfold loaderEnd; omega

/-- **M1 fails**: with a long branch and name, the loader is cut off in every
window narrower than 144 columns. -/
theorem long_names_hide_the_loader (width : Nat) (h : width < 144) :
    ¬ LoaderSeen ⟨13, 32, 80, 5, 18, 2⟩ width := by
  unfold LoaderSeen loaderEnd branchColumns nameColumns
  dsimp only
  split <;> (try split) <;> omega

/-- An ordinary file name hides it too, in a 40 column split. -/
theorem a_plain_name_hides_the_loader :
    ¬ LoaderSeen ⟨10, 4, 21, 0, 12, 2⟩ 40 := by
  unfold LoaderSeen; decide

/-! The two theorems above are about the line as it was.  `Design` is the rule
`tuned-modeline--render` follows now. -/

namespace Design

/-- The loader's room is set aside first, then the name's. -/
def room (l : Line) (width : Nat) : Nat := width - l.block - l.loader

/-- With no loader nothing is cut. -/
def nameColumns (l : Line) (width : Nat) : Nat :=
  if l.loader = 0 then Width.nameColumns l width else
  1 + min (min l.name (max 12 (width / 2))) (room l width - 1 - l.mark) + l.mark

def branchColumns (l : Line) (width : Nat) : Nat :=
  if l.loader = 0 ∨
      Width.branchColumns l width ≤ room l width - nameColumns l width then
    Width.branchColumns l width
  else 0

def loaderEnd (l : Line) (width : Nat) : Nat :=
  l.block + branchColumns l width + nameColumns l width + l.loader

/-- **M1**: the loader is seen whenever the state block, the state marks and it
fit at all, whatever the branch and the name. -/
theorem loader_seen (l : Line) (width : Nat) (has : 0 < l.loader)
    (h : l.block + 1 + l.mark + l.loader ≤ width) :
    loaderEnd l width ≤ width := by
  have hne : l.loader ≠ 0 := by omega
  unfold loaderEnd branchColumns nameColumns room
  simp only [hne, false_or, ite_false]
  split <;> omega

/-- And where the old line fitted, nothing changes. -/
theorem unchanged_when_it_fits (l : Line) (width : Nat) (h : LoaderSeen l width) :
    branchColumns l width = Width.branchColumns l width ∧
      nameColumns l width = Width.nameColumns l width := by
  unfold LoaderSeen Width.loaderEnd at h
  have hn : nameColumns l width = Width.nameColumns l width := by
    unfold nameColumns room
    split
    · rfl
    · unfold Width.nameColumns at h ⊢; omega
  refine ⟨?_, hn⟩
  unfold branchColumns room
  rw [hn]
  split
  · rfl
  · rename_i hc
    exact absurd (Or.inr (by omega)) hc

end Design
end Width
end Tuned.Composition
