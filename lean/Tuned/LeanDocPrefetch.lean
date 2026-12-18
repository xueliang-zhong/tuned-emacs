import Tuned.LeanDoc

/-
# Writing the documentation table when a `.lean` file is opened

Spec first: no Lisp implements this yet.

The first `K` of a toolchain waits some ten seconds for its table.  Opening a
`.lean` file writes it ahead, once Emacs is idle.  This adds one event to the
commands of `Tuned.LeanDoc`.

## Goals

* P1 Opening a file changes nothing on the screen and cancels no `K`.
* P2 Opening a file never makes elan download a toolchain.
* P3 After any sequence of commands and openings, `Tuned.LeanDoc.Ok` holds: at
  most one build runs for a toolchain, and only the last `K` is answered.
* P4 A `K` pressed while the table is being written is answered when it is
  there, without a second build.
* P5 A `K` pressed after that is answered at once.
* P6 Opening files tries each toolchain at most once, so a build that fails
  is not repeated by every file; `K` still tries again.
* P7 A table stays good: only another toolchain or another export program
  text makes a new one.  A checkout, which changes the program's time, a
  restart of Emacs and the passing of time do not.
-/

namespace Tuned.LeanDocPrefetch

open Tuned.LeanDoc

structure PState where
  s : State
  tried : List Ver

inductive PEvent
  | cmd (e : Event)                      -- a `K` and what follows from it
  | visit (v : Ver) (installed : Bool)   -- idle, after a file of `v` was opened

def pstep (p : PState) : PEvent → PState
  | .cmd e => { p with s := step p.s e }
  | .visit v installed =>
      if installed = true ∧ v ∉ p.s.cached ∧ v ∉ p.s.building ∧ v ∉ p.tried then
        ⟨{ p.s with building := v :: p.s.building }, v :: p.tried⟩
      else p

def prun (es : List PEvent) : PState := es.foldl pstep ⟨Tuned.LeanDoc.init, []⟩

/-- **P1.** -/
theorem visit_is_silent (p : PState) (v : Ver) (i : Bool) :
    let q := pstep p (.visit v i)
    q.s.shown = p.s.shown ∧ q.s.waiting = p.s.waiting ∧
      q.s.asked = p.s.asked ∧ q.s.cached = p.s.cached := by
  simp only [pstep]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **P2**: nothing is run for a toolchain that is not installed. -/
theorem uninstalled_is_left_alone (p : PState) (v : Ver) :
    pstep p (.visit v false) = p := by
  simp [pstep]

theorem pstep_ok (p : PState) (e : PEvent) (h : Ok p.s) : Ok (pstep p e).s := by
  cases e with
  | cmd e => exact step_ok p.s e h
  | visit v i =>
      simp only [pstep]
      split
      · rename_i hc
        exact ⟨List.nodup_cons.mpr ⟨hc.2.2.1, h.one⟩, h.shown, h.waiting⟩
      · exact h

/-- **P3.** -/
theorem prun_ok (es : List PEvent) : Ok (prun es).s := by
  have : ∀ p : PState, Ok p.s → Ok (es.foldl pstep p).s := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun p h => ih _ (pstep_ok p e h)
  exact this _ ⟨by simp [Tuned.LeanDoc.init], by simp [Tuned.LeanDoc.init],
    by simp [Tuned.LeanDoc.init]⟩

/-- **P4.** -/
theorem press_while_writing (p : PState) (v : Ver) (q : Str)
    (hb : v ∈ p.s.building) (hc : v ∉ p.s.cached) :
    let p' := pstep p (.cmd (.press v q))
    p'.s.building = p.s.building ∧
      (pstep p' (.cmd (.built v))).s.shown = some (v, v, q) := by
  simp [pstep, step, hb, hc]

/-- **P5.** -/
theorem press_after_writing (p : PState) (v : Ver) (q : Str)
    (hb : v ∈ p.s.building) :
    let p' := pstep (pstep p (.cmd (.built v))) (.cmd (.press v q))
    p'.s.shown = some (v, v, q) ∧ p'.s.waiting = none := by
  have h : v ∈ (step p.s (.built v)).cached := by
    simp only [step, hb, ite_true]
    split
    · split <;> simp
    · simp
  have press : ∀ t : State, v ∈ t.cached →
      (step t (.press v q)).shown = some (v, v, q) ∧
        (step t (.press v q)).waiting = none := by
    intro t ht; simp [step, ht]
  exact press _ h

theorem tried_only_grows (p : PState) (e : PEvent) (v : Ver)
    (h : v ∈ p.tried) : v ∈ (pstep p e).tried := by
  cases e with
  | cmd e => exact h
  | visit w i =>
      simp only [pstep]
      split
      · exact List.mem_cons_of_mem _ h
      · exact h

/-- **P6**: once tried, no later opening does anything for `v`, whatever
happened in between. -/
theorem tried_at_most_once (es : List PEvent) (p : PState) (v : Ver) (i : Bool)
    (h : v ∈ p.tried) :
    pstep (es.foldl pstep p) (.visit v i) = es.foldl pstep p := by
  have : v ∈ (es.foldl pstep p).tried := by
    induction es generalizing p with
    | nil => exact h
    | cons e t ih => exact ih _ (tried_only_grows p e v h)
  simp [pstep, this]

/-! ## The name of a table, under changes of the world -/

/-- What the machine holds that could decide a table's name. -/
structure World where
  prefix_ : String      -- where the toolchain is installed
  leanTime : Nat        -- the time of its `lean`, new after an update
  script : String       -- the text of the export program
  scriptTime : Nat      -- its time on disk
  tables : List (String × Nat × String) -- names of the tables on disk

/-- The name stands for the hash of these three; the hash is taken to be
without collisions. -/
def name (w : World) : String × Nat × String := (w.prefix_, w.leanTime, w.script)

inductive Change
  | checkout (time : Nat) -- git rewrites the program with the same text
  | restart               -- Emacs forgets its state, the disk stays
  | write                 -- the export program ran

def apply (w : World) : Change → World
  | .checkout t => { w with scriptTime := t }
  | .restart => w
  | .write => { w with tables := name w :: w.tables }

/-- **P7**: none of these changes the name. -/
theorem changes_keep_the_name (w : World) (cs : List Change) :
    name (cs.foldl apply w) = name w := by
  induction cs generalizing w with
  | nil => rfl
  | cons c rest ih =>
      rw [List.foldl_cons, ih]
      cases c <;> rfl

/-- **P7**: once written, the table is found after any of them. -/
theorem written_stays_found (w : World) (cs : List Change) :
    let after := cs.foldl apply (apply w .write)
    name after ∈ after.tables := by
  have keep : ∀ (cs : List Change) (w : World), name w ∈ w.tables →
      name (cs.foldl apply w) ∈ (cs.foldl apply w).tables := by
    intro cs
    induction cs with
    | nil => exact fun _ h => h
    | cons c rest ih =>
        intro w h
        refine ih _ ?_
        cases c with
        | checkout t => exact h
        | restart => exact h
        | write => exact List.mem_cons_self
  exact keep cs _ List.mem_cons_self

/-- **P7**, the other way: another text is another name. -/
theorem new_text_new_name (w : World) (text : String) (h : text ≠ w.script) :
    name { w with script := text } ≠ name w := by
  simp [name, h]

end Tuned.LeanDocPrefetch
