/-
# A Lean model of the core of `tuned-spinner`

`tuned-spinner.el` keeps, per buffer, a small state plist:

```elisp
(list :render render :frames frames :interval interval
      :frame 0 :ticks 0 :limit (plist-get args :limit))
```

`tuned-spinner-tick` advances `:frame` modulo the number of frames, counts
the tick, and stops when the tick count passes `:limit`:

```elisp
(let ((ticks (1+ (plist-get state :ticks)))
      (limit (plist-get state :limit)))
  ...
  (if (and limit (> ticks limit))
      (tuned-spinner-stop)
    (let ((frame (mod (1+ (plist-get state :frame))
                      (length frames))))
      ...)))
```

This file models that transition relation exactly and proves the properties
the UI relies on: the frame index is always in bounds, the no-limit animation
is periodic, `:limit` has an exact stop time, and `:limit 0` still draws the
initial frame.  It also records the boundary at which the docstring and the
implementation disagree (see `limit_draws_one_more_than_the_docstring`).
-/

namespace Tuned.Spinner

/-- The parts of the per-buffer loader state that decide what the next frame
is.  The renderer, timer, buffer and face are deliberately left out: they do
not influence the frame arithmetic. -/
structure State where
  /-- `(length frames)` in the Elisp state. -/
  frameCount : Nat
  /-- `(plist-get state :frame)`, normally in `[0, frameCount)`. -/
  frame : Nat
  /-- `(plist-get state :ticks)`: how many timer ticks ran. -/
  ticks : Nat
  /-- `(plist-get state :limit)`: `nil` means "run until stopped". -/
  limit : Option Nat
  deriving Repr, DecidableEq

/-- The state a well-behaved loader is in.  `tuned-spinner-start` rejects a
nil frame list, and every frame it draws has an index below the length. -/
def State.WellFormed (s : State) : Prop :=
  0 < s.frameCount ∧ s.frame < s.frameCount

/-- One tick that keeps running: `ticks` grows and `frame` wraps around. -/
def State.advance (s : State) : State :=
  { s with
    ticks := s.ticks + 1
    frame := (s.frame + 1) % s.frameCount }

/-- `tuned-spinner-tick` as a partial transition: `none` is `tuned-spinner-stop`. -/
def State.tick (s : State) : Option State :=
  match s.limit with
  | none => some s.advance
  | some limit =>
      if limit < s.ticks + 1 then none else some s.advance

/-- The state built by `tuned-spinner-start` for a concrete style. -/
def State.start (frameCount : Nat) (limit : Option Nat := none) : State :=
  { frameCount := frameCount, frame := 0, ticks := 0, limit := limit }

/-! ## One tick -/

theorem tick_wellFormed {s s' : State} (h : s.WellFormed)
    (ht : s.tick = some s') : s'.WellFormed := by
  unfold State.tick at ht
  cases hlim : s.limit with
  | none =>
      simp [hlim] at ht
      cases ht
      exact ⟨h.1, Nat.mod_lt _ h.1⟩
  | some limit =>
      simp only [hlim] at ht
      by_cases hrun : limit < s.ticks + 1
      · simp [hrun] at ht
      · simp [hrun] at ht
        cases ht
        exact ⟨h.1, Nat.mod_lt _ h.1⟩

theorem tick_ticks {s s' : State} (ht : s.tick = some s') :
    s'.ticks = s.ticks + 1 := by
  unfold State.tick at ht
  cases hlim : s.limit with
  | none =>
      simp [hlim] at ht
      cases ht
      rfl
  | some limit =>
      simp only [hlim] at ht
      by_cases hrun : limit < s.ticks + 1
      · simp [hrun] at ht
      · simp [hrun] at ht
        cases ht
        rfl

theorem tick_frame {s s' : State} (ht : s.tick = some s') :
    s'.frame = (s.frame + 1) % s.frameCount := by
  unfold State.tick at ht
  cases hlim : s.limit with
  | none =>
      simp [hlim] at ht
      cases ht
      rfl
  | some limit =>
      simp only [hlim] at ht
      by_cases hrun : limit < s.ticks + 1
      · simp [hrun] at ht
      · simp [hrun] at ht
        cases ht
        rfl

theorem tick_frameCount {s s' : State} (ht : s.tick = some s') :
    s'.frameCount = s.frameCount := by
  unfold State.tick at ht
  cases hlim : s.limit with
  | none =>
      simp [hlim] at ht
      cases ht
      rfl
  | some limit =>
      simp only [hlim] at ht
      by_cases hrun : limit < s.ticks + 1
      · simp [hrun] at ht
      · simp [hrun] at ht
        cases ht
        rfl

theorem tick_limit {s s' : State} (ht : s.tick = some s') :
    s'.limit = s.limit := by
  unfold State.tick at ht
  cases hlim : s.limit with
  | none =>
      simp [hlim] at ht
      cases ht
      simp [State.advance, hlim]
  | some limit =>
      simp only [hlim] at ht
      by_cases hrun : limit < s.ticks + 1
      · simp [hrun] at ht
      · simp [hrun] at ht
        cases ht
        simp [State.advance, hlim]

/-- A tick runs exactly when the new tick count does not pass the limit. -/
theorem tick_isSome_iff (s : State) :
    s.tick.isSome ↔
      match s.limit with
      | none => True
      | some limit => s.ticks + 1 ≤ limit := by
  unfold State.tick
  cases hlim : s.limit <;> simp [hlim]

/-! ## Many ticks -/

/-- Run `n` ticks, stopping early as `tuned-spinner-tick` does. -/
def State.run (s : State) : Nat → Option State
  | 0 => some s
  | n + 1 =>
      match s.run n with
      | none => none
      | some t => t.tick

@[simp] theorem run_zero (s : State) : s.run 0 = some s := rfl

theorem run_succ (s : State) (n : Nat) :
    s.run (n + 1) = (s.run n).bind State.tick := by
  cases h : s.run n <;> simp [State.run, h]

theorem run_ticks_aux (n : Nat) : ∀ (s t : State), s.run n = some t →
    t.ticks = s.ticks + n := by
  induction n with
  | zero =>
      intro s t h
      simp only [State.run] at h
      cases h
      simp
  | succ n ih =>
      intro s t h
      rw [run_succ] at h
      cases hr : s.run n with
      | none => simp [hr] at h
      | some u =>
          simp [hr] at h
          have htu : u.tick = some t := by simpa using h
          have ht := tick_ticks htu
          have hu := ih s u hr
          omega

theorem run_ticks {s t : State} {n : Nat} (h : s.run n = some t) :
    t.ticks = s.ticks + n :=
  run_ticks_aux n s t h

theorem run_limit_aux (n : Nat) : ∀ (s t : State), s.run n = some t →
    t.limit = s.limit := by
  induction n with
  | zero =>
      intro s t h
      simp only [State.run] at h
      cases h
      rfl
  | succ n ih =>
      intro s t h
      rw [run_succ] at h
      cases hr : s.run n with
      | none => simp [hr] at h
      | some u =>
          simp [hr] at h
          have htu : u.tick = some t := by simpa using h
          have ht := tick_limit htu
          have hu := ih s u hr
          exact ht.trans hu

theorem run_limit {s t : State} {n : Nat} (h : s.run n = some t) :
    t.limit = s.limit :=
  run_limit_aux n s t h

theorem run_wellFormed_aux (n : Nat) : ∀ (s t : State), s.run n = some t →
    s.WellFormed → t.WellFormed := by
  induction n with
  | zero =>
      intro s t h hwf
      simp only [State.run] at h
      cases h
      exact hwf
  | succ n ih =>
      intro s t h hwf
      rw [run_succ] at h
      cases hr : s.run n with
      | none => simp [hr] at h
      | some u =>
          simp [hr] at h
          exact tick_wellFormed (ih s u hr hwf) (by simpa using h)

theorem run_wellFormed {s t : State} {n : Nat} (h : s.run n = some t)
    (hwf : s.WellFormed) : t.WellFormed :=
  run_wellFormed_aux n s t h hwf

theorem run_frameCount_aux (n : Nat) : ∀ (s t : State), s.run n = some t →
    t.frameCount = s.frameCount := by
  induction n with
  | zero =>
      intro s t h
      simp only [State.run] at h
      cases h
      rfl
  | succ n ih =>
      intro s t h
      rw [run_succ] at h
      cases hr : s.run n with
      | none => simp [hr] at h
      | some u =>
          simp [hr] at h
          have hu := ih s u hr
          unfold State.tick at h
          cases hlim : u.limit with
          | none =>
              simp [hlim] at h
              cases h
              simpa [State.advance] using hu
          | some limit =>
              simp only [hlim] at h
              by_cases hrun : limit < u.ticks + 1
              · simp [hrun] at h
              · simp [hrun] at h
                cases h
                simpa [State.advance] using hu

theorem run_frameCount {s t : State} {n : Nat} (h : s.run n = some t) :
    t.frameCount = s.frameCount :=
  run_frameCount_aux n s t h

/-- Successor under a modulus. -/
theorem mod_succ (a n : Nat) : (a + 1) % n = ((a % n) + 1) % n := by
  cases n with
  | zero => simp
  | succ k =>
      rw [Nat.add_mod]
      simp

theorem run_frame_aux (n : Nat) : ∀ (s t : State), s.run n = some t →
    s.WellFormed → t.frame = (s.frame + n) % s.frameCount := by
  induction n with
  | zero =>
      intro s t h hwf
      simp only [State.run] at h
      cases h
      simp [Nat.mod_eq_of_lt hwf.2]
  | succ n ih =>
      intro s t h hwf
      rw [run_succ] at h
      cases hr : s.run n with
      | none => simp [hr] at h
      | some u =>
          simp [hr] at h
          have htu : u.tick = some t := by simpa using h
          have hu := ih s u hr hwf
          have huwf := run_wellFormed hr hwf
          have htframe := tick_frame htu
          have hcount : 0 < s.frameCount := hwf.1
          have hcountu := run_frameCount hr
          rw [htframe, hu, hcountu]
          rw [← mod_succ]
          congr 1

theorem run_frame {s t : State} {n : Nat} (h : s.run n = some t)
    (hwf : s.WellFormed) :
    t.frame = (s.frame + n) % s.frameCount :=
  run_frame_aux n s t h hwf

theorem run_frame_lt {s t : State} {n : Nat} (h : s.run n = some t)
    (hwf : s.WellFormed) : t.frame < s.frameCount := by
  have hlt := (run_wellFormed h hwf).2
  have hcount := run_frameCount h
  omega

/-- With no limit the loader never stops. -/
theorem run_none_isSome_aux (n : Nat) : ∀ (s : State), s.limit = none →
    (s.run n).isSome := by
  induction n with
  | zero => intro s h; simp
  | succ n ih =>
      intro s h
      rw [run_succ]
      cases hr : s.run n with
      | none =>
          have his := ih s h
          simp [hr] at his
      | some t =>
          have htlim := run_limit hr
          have htlim' : t.limit = none := htlim.trans h
          simp [hr, State.tick, htlim']

theorem run_none_isSome (s : State) (n : Nat) (h : s.limit = none) :
    (s.run n).isSome :=
  run_none_isSome_aux n s h

/-- With a limit, a loader that started at tick `ticks` is running after
`n` ticks exactly while `ticks + n` has not passed the limit. -/
theorem run_isSome_iff_limit_aux (n : Nat) :
    ∀ (s : State) (limit : Nat), s.limit = some limit → s.ticks ≤ limit →
      ((s.run n).isSome ↔ s.ticks + n ≤ limit) := by
  induction n with
  | zero =>
      intro s limit hlim hstart
      simp [hstart]
  | succ n ih =>
      intro s limit hlim hstart
      rw [run_succ]
      cases hr : s.run n with
      | none =>
          have hfalse : ¬ s.ticks + n ≤ limit := by
            have := ih s limit hlim hstart
            simpa [hr] using this
          simp [hr]
          omega
      | some t =>
          have htrue : s.ticks + n ≤ limit := by
            have := ih s limit hlim hstart
            simpa [hr] using this
          have htlim : t.limit = some limit := by
            rw [run_limit hr, hlim]
          have htticks := run_ticks hr
          have htick : t.tick.isSome ↔ t.ticks + 1 ≤ limit := by
            rw [tick_isSome_iff, htlim]
          simp only [Option.isSome_bind]
          simp [hr]
          cases htt : t.tick with
          | none =>
              have : ¬ t.ticks + 1 ≤ limit := by
                rw [← htick]
                simp [htt]
              simp [htt]
              omega
          | some t' =>
              have : t.ticks + 1 ≤ limit := by
                rw [← htick]
                simp [htt]
              simp [htt]
              omega

theorem run_isSome_iff_limit {s : State} {limit : Nat}
    (h : s.limit = some limit) (hstart : s.ticks ≤ limit) (n : Nat) :
    (s.run n).isSome ↔ s.ticks + n ≤ limit :=
  run_isSome_iff_limit_aux n s limit h hstart

/-- A loader with limit `limit` stops exactly on tick `limit + 1`. -/
theorem run_limit_stops_at (limit n : Nat) :
    ((State.start 3 (some limit)).run n).isSome ↔ n ≤ limit := by
  have h := run_isSome_iff_limit (s := State.start 3 (some limit))
      (limit := limit) (by rfl) (by simp [State.start]) n
  simpa [State.start] using h

/-- Before the stop tick the loader is still running. -/
theorem run_limit_runs_until (limit n : Nat) (hn : n ≤ limit) :
    ∃ t, (State.start 3 (some limit)).run n = some t := by
  have h := run_limit_stops_at limit n
  cases hr : (State.start 3 (some limit)).run n with
  | none => simp [hr] at h; omega
  | some t => exact ⟨t, rfl⟩

theorem run_limit_stopped_after (limit n : Nat) (hn : limit < n) :
    (State.start 3 (some limit)).run n = none := by
  have h := run_limit_stops_at limit n
  cases hr : (State.start 3 (some limit)).run n with
  | none => rfl
  | some t => simp [hr] at h; omega

/-! ## The frames that reach the renderer -/

/-- The sequence of frames drawn from `s`, for at most `n` ticks.  The first
element is the frame drawn by `tuned-spinner-start` before any timer fires. -/
def State.draws (s : State) : Nat → List Nat
  | 0 => [s.frame]
  | n + 1 =>
      match s.tick with
      | none => [s.frame]
      | some t => s.frame :: t.draws n

theorem draws_length_le (s : State) (n : Nat) :
    (s.draws n).length ≤ n + 1 := by
  induction n generalizing s with
  | zero => simp [State.draws]
  | succ n ih =>
      simp only [State.draws]
      split
      · simp
      · simp [ih]

theorem draws_length_of_no_limit (s : State) (n : Nat) (h : s.limit = none) :
    (s.draws n).length = n + 1 := by
  induction n generalizing s with
  | zero => simp [State.draws]
  | succ n ih =>
      simp only [State.draws]
      rw [show s.tick = some s.advance by simp [State.tick, h]]
      simp only [List.length_cons]
      rw [ih s.advance (by simp [State.advance, h])]

/-- Generalized frame-count theorem: a loader whose `ticks` is already `t`
draws `min (limit - t + 1) (n + 1)` frames for at most `n` ticks. -/
theorem draws_length_with_limit_aux (s : State) (limit n : Nat)
    (hlim : s.limit = some limit) (hstart : s.ticks ≤ limit) :
    (s.draws n).length = min (limit - s.ticks + 1) (n + 1) := by
  induction n generalizing s with
  | zero =>
      simp [State.draws]
  | succ n ih =>
      simp only [State.draws]
      cases ht : s.tick with
      | none =>
          have hstop : limit < s.ticks + 1 := by
            by_cases hle : s.ticks + 1 ≤ limit
            · have : s.tick.isSome := by
                rw [tick_isSome_iff, hlim]
                exact hle
              simp [ht] at this
            · omega
          have hstop' : s.ticks = limit := by omega
          simp only [ht]
          simp [hstop']
      | some t =>
          have hrun : s.ticks + 1 ≤ limit := by
            by_cases hle : s.ticks + 1 ≤ limit
            · exact hle
            · have : ¬ s.tick.isSome := by
                rw [tick_isSome_iff, hlim]
                omega
              simp [ht] at this
          have htlim : t.limit = some limit := by
            rw [tick_limit ht, hlim]
          have htticks : t.ticks = s.ticks + 1 := tick_ticks ht
          have hih := ih t htlim (by omega)
          simp only [List.length_cons]
          rw [hih]
          simp only [htticks] at hih ⊢
          omega

theorem draws_length_with_limit (limit n : Nat) :
    ((State.start 3 (some limit)).draws n).length =
      min (limit + 1) (n + 1) := by
  have h := draws_length_with_limit_aux (State.start 3 (some limit)) limit n
      (by rfl) (by simp [State.start])
  simpa [State.start] using h

/-- `:limit L` draws the initial frame and one frame per tick `1 .. L`, so it
draws `L + 1` frames in total.  The docstring says "stop after this many
frames"; the ERT test codifies the implementation's extra initial frame, so
this is a documentation mismatch and not a rendering bug. -/
theorem limit_draws_one_more_than_the_docstring (limit : Nat) :
    ((State.start 3 (some limit)).draws limit).length = limit + 1 := by
  rw [draws_length_with_limit]
  omega

theorem limit_zero_draws_initial_frame :
    ((State.start 3 (some 0)).draws 0) = [0] := rfl

theorem limit_zero_draws_one_frame (n : Nat) :
    ((State.start 3 (some 0)).draws n).length = 1 := by
  rw [draws_length_with_limit]
  simp

theorem limit_one_draws_two_frames :
    ((State.start 3 (some 1)).draws 1) = [0, 1] := by
  decide

/-- Every frame the renderer receives is a valid index. -/
theorem draws_bounded {s : State} (hwf : s.WellFormed) (n : Nat) :
    ∀ f ∈ s.draws n, f < s.frameCount := by
  induction n generalizing s with
  | zero =>
      intro f hf
      simp [State.draws] at hf
      subst hf
      exact hwf.2
  | succ n ih =>
      simp only [State.draws]
      split
      · intro f hf
        simp at hf
        subst hf
        exact hwf.2
      · rename_i t htick
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact hwf.2
        · have hlt := ih (tick_wellFormed hwf htick) f hf
          have hcount := tick_frameCount htick
          omega

/-- With no limit, after `n` ticks the frame is exactly the modular successor. -/
theorem no_limit_run_frame (s : State) (n : Nat) (h : s.limit = none)
    (hwf : s.WellFormed) :
    ∃ t, s.run n = some t ∧ t.frame = (s.frame + n) % s.frameCount := by
  have hsome := run_none_isSome s n h
  cases hr : s.run n with
  | none => simp [hr] at hsome
  | some t => exact ⟨t, rfl, run_frame hr hwf⟩

/-- The no-limit animation is periodic with the frame count. -/
theorem no_limit_frame_period (s : State) (n : Nat) (h : s.limit = none)
    (hwf : s.WellFormed) :
    (s.frame + (n + s.frameCount)) % s.frameCount =
      (s.frame + n) % s.frameCount := by
  rw [Nat.add_mod, Nat.add_mod]
  simp [Nat.mod_self]

/-! ## The frame-list guard

`tuned-spinner-start` first maps the requested frames through `mapcar`:

```elisp
(frames (mapcar (lambda (frame) ...)
                (or (plist-get args :frames)
                    (tuned-spinner--frames-for style))))
```

`mapcar` accepts lists, vectors and strings, and always returns a list, so the
later `(unless frames (user-error ...))` sees nil for every empty input of
every shape.  The guard is therefore correct; an empty vector cannot bypass
it.  The model records that normalization and proves the rejection. -/

inductive FrameInput where
  | list (values : List Nat)
  | vector (values : List Nat)
  | string (values : List Char)

/-- The length of the list `mapcar` returns. -/
def FrameInput.mappedLength : FrameInput → Nat
  | .list values => values.length
  | .vector values => values.length
  | .string values => values.length

/-- The `(unless frames ...)` guard after `mapcar`. -/
def FrameInput.acceptedByGuard (f : FrameInput) : Prop :=
  f.mappedLength > 0

theorem empty_list_is_rejected :
    ¬ (FrameInput.list []).acceptedByGuard := by
  simp [FrameInput.acceptedByGuard, FrameInput.mappedLength]

theorem empty_vector_is_rejected :
    ¬ (FrameInput.vector []).acceptedByGuard := by
  simp [FrameInput.acceptedByGuard, FrameInput.mappedLength]

theorem empty_string_is_rejected :
    ¬ (FrameInput.string []).acceptedByGuard := by
  simp [FrameInput.acceptedByGuard, FrameInput.mappedLength]

theorem nonempty_list_is_accepted :
    (FrameInput.list [0]).acceptedByGuard := by
  simp [FrameInput.acceptedByGuard, FrameInput.mappedLength]

end Tuned.Spinner
