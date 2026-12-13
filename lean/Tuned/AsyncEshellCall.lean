/-
# Async eshell: commands the worker hands back

A command defined as `eshell/NAME` in this Emacs (`vim`, `fzf`) cannot run in
the worker.  The worker sends a `call`; this Emacs runs it later, from a
timer, because it may read from the minibuffer.  So accepting a call and
running it are two events, and anything may happen between them.

## Specification

* C1 offered: only a name this Emacs offered ever runs.
* C2 in time: a call is accepted only from the live worker, about the running
  command.
* C3 no side doors: a call changes nothing of the shell (`AsyncEshell.State`).
* C4 once, in order: firing loses, repeats and reorders nothing.
* C5 interrupted means interrupted: after `C-c C-c` or a dead worker, nothing
  accepted before runs, however late.
-/

import Tuned.AsyncEshell

namespace Tuned.AsyncEshellCall

open Tuned.AsyncEshell (State Why current)

structure Shell where
  core : State
  pending : List String     -- accepted, not yet run
  ran : List String         -- run, oldest first
  deriving DecidableEq, Repr

def init (dir : String) : Shell :=
  { core := AsyncEshell.init dir, pending := [], ran := [] }

inductive Event
  | core (event : AsyncEshell.Event)
  | call (epoch id : Nat) (name : String)
  | fire                                   -- the timer

def isStop : AsyncEshell.Event → Bool
  | .stop _ => true
  | _ => false

def step (offered : String → Bool) (s : Shell) : Event → Shell
  | .core ev =>
      { s with core := AsyncEshell.step s.core ev
               pending := if isStop ev then [] else s.pending }
  | .call e i name =>
      if current s.core e i && offered name then
        { s with pending := s.pending ++ [name] }
      else s
  | .fire =>
      match s.pending with
      | [] => s
      | name :: rest => { s with pending := rest, ran := s.ran ++ [name] }

def run (offered : String → Bool) (s : Shell) (es : List Event) : Shell :=
  es.foldl (step offered) s

/-! ## C1 -/

def Offered (offered : String → Bool) (s : Shell) : Prop :=
  ∀ n ∈ s.ran ++ s.pending, offered n = true

theorem offered_step (offered : String → Bool) (s : Shell) (ev : Event)
    (h : Offered offered s) : Offered offered (step offered s ev) := by
  intro n mem
  cases ev with
  | core e =>
      simp only [step] at mem
      rcases List.mem_append.mp mem with m | m
      · exact h n (List.mem_append_left _ m)
      · split at m
        · cases m
        · exact h n (List.mem_append_right _ m)
  | call e i name =>
      simp only [step] at mem
      split at mem
      · rename_i ok
        simp only [Bool.and_eq_true] at ok
        simp only [← List.append_assoc] at mem
        rcases List.mem_append.mp mem with m | m
        · exact h n m
        · simp at m; subst m; exact ok.2
      · exact h n mem
  | fire =>
      simp only [step] at mem
      split at mem
      · exact h n mem
      · rename_i name rest waiting
        apply h n
        rw [waiting]
        simpa using mem

/-- Whatever arrives, only offered names are ever run or waiting. -/
theorem only_offered_run (offered : String → Bool) (dir : String)
    (es : List Event) : ∀ n ∈ (run offered (init dir) es).ran,
    offered n = true := by
  have all : ∀ s, Offered offered s → Offered offered (run offered s es) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e rest ih => exact fun s h => ih _ (offered_step offered s e h)
  intro n mem
  exact all (init dir) (by intro x hx; simp [init] at hx) n
    (List.mem_append_left _ mem)

/-! ## C2, C3, C4 -/

theorem call_not_current (offered : String → Bool) (s : Shell) (e i : Nat)
    (name : String) (old : current s.core e i = false) :
    step offered s (.call e i name) = s := by
  simp [step, old]

theorem call_keeps_core (offered : String → Bool) (s : Shell) (e i : Nat)
    (name : String) : (step offered s (.call e i name)).core = s.core := by
  simp only [step]; split <;> rfl

theorem fire_keeps_core (offered : String → Bool) (s : Shell) :
    (step offered s .fire).core = s.core := by
  simp only [step]; split <;> rfl

theorem fire_keeps_all (offered : String → Bool) (s : Shell) :
    (step offered s .fire).ran ++ (step offered s .fire).pending =
      s.ran ++ s.pending := by
  simp only [step]
  split
  · rfl
  · rename_i name rest waiting
    simp [waiting]

/-! ## C5 -/

theorem stop_drops (offered : String → Bool) (s : Shell) (why : Why) :
    (step offered s (.core (.stop why))).pending = [] := by
  simp [step, isStop]

theorem epoch_grows (offered : String → Bool) (s : Shell) (es : List Event) :
    s.core.epoch ≤ (run offered s es).core.epoch := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
      refine Nat.le_trans ?_ (ih (step offered s e))
      cases e with
      | core ev => exact AsyncEshell.epoch_grows s.core [ev]
      | call e i name => rw [call_keeps_core]; exact Nat.le_refl _
      | fire => rw [fire_keeps_core]; exact Nat.le_refl _

/-- A late call of the stopped worker is not accepted, however late. -/
theorem no_ghost_calls (offered : String → Bool) (s : Shell) (why : Why)
    (es : List Event) (i : Nat) (name : String) :
    let later := run offered (step offered s (.core (.stop why))) es
    step offered later (.call s.core.epoch i name) = later := by
  intro later
  have newer : s.core.epoch < later.core.epoch :=
    Nat.lt_of_lt_of_le (AsyncEshell.stop_recovers s.core why).2.2.2
      (epoch_grows offered (step offered s (.core (.stop why))) es)
  apply call_not_current
  simp [current]
  intro same; omega

/-! ## What the first version did

It checked the call when it arrived and left the timer alone at `C-c C-c`. -/

def before (offered : String → Bool) (s : Shell) : Event → Shell
  | .core ev => { s with core := AsyncEshell.step s.core ev }
  | ev => step offered s ev

/-- It ran a command after the interrupt: `fzf` would open its minibuffer
when the user had just stopped the line. -/
theorem before_runs_after_interrupt :
    (([.core (.submit "fzf"), .call 0 0 "fzf", .core (.stop .interrupted),
       .fire] : List Event).foldl (before fun _ => true) (init "/")).ran =
      ["fzf"] := by decide

theorem now_does_not :
    (run (fun _ => true) (init "/")
      [.core (.submit "fzf"), .call 0 0 "fzf", .core (.stop .interrupted),
       .fire]).ran = [] := by decide

/-- The command may well have ended when the timer fires: the call still
runs.  Asking whether it is still current at that moment would lose it. -/
theorem runs_after_its_line_ends :
    (run (fun _ => true) (init "/")
      [.core (.submit "vim a"), .call 0 0 "vim", .core (.done 0 0 "/"),
       .fire]).ran = ["vim"] := by decide

end Tuned.AsyncEshellCall
