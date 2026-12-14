/-
# The busy mark and `Narrow` in the mode line

A design proved before the Lisp was written; `now` is the code it replaced.

* The busy mark is on only while `org-indent` is indexing the buffer.
* The mark and `Narrow` are seen at every width that holds the state block and
  them, whatever the branch and the buffer name.
-/

import Tuned.Composition

namespace Tuned.ModelineBusy

/-! ## When the mark is on

One buffer, as `org-indent` and the spinner see it. -/

structure Buffer where
  /-- `org-indent-mode`, a buffer-local variable. -/
  mode : Bool
  /-- The buffer is on `org-indent-agentized-buffers`, a global list. -/
  listed : Bool
  /-- The spinner runs, so the mark is drawn. -/
  spinning : Bool
  deriving DecidableEq

inductive Event
  | enable
  | disable
  /-- The agent's idle slice; `finishes` when it reaches the end. -/
  | slice (finishes : Bool)
  /-- A new major mode: local variables go, the global list stays. -/
  | major
  deriving DecidableEq

def start : Buffer := ⟨false, false, false⟩

/-- Invariant: the mark is on only while the buffer is being indexed. -/
def Honest (b : Buffer) : Prop := b.spinning = true → b.mode = true ∧ b.listed = true

instance (b : Buffer) : Decidable (Honest b) := by unfold Honest; infer_instance

/-- `xueliang-org-indent--around`, as it was. -/
def now : Event → Buffer → Buffer
  | .enable, b => { b with mode := true, listed := true }
  | .disable, b => { b with mode := false, listed := false }
  | .slice finishes, b =>
      if b.listed then
        -- `org-indent-initialize-buffer` does nothing with the mode off,
        -- and then leaves the buffer on the list.
        let listed := !(b.mode && finishes)
        { b with listed := listed, spinning := listed }
      else b
  | .major, b => { b with mode := false, spinning := false }

/-- The rule the Lisp follows: the mode's hook stops the spinner when the mode
goes off, and the advice starts it only with the mode on. -/
def fixed : Event → Buffer → Buffer
  | .enable, b => { b with mode := true, listed := true }
  | .disable, _ => ⟨false, false, false⟩
  | .slice finishes, b =>
      if b.listed && b.mode then
        { b with listed := !finishes, spinning := !finishes }
      else b
  | .major, b => { b with mode := false, spinning := false }

def run (step : Event → Buffer → Buffer) (events : List Event) : Buffer :=
  events.foldl (fun b e => step e b) start

/-- **The old rule fails**: turning `org-indent-mode` off during indexing leaves the
spinner running, and no later slice comes to stop it. -/
theorem disable_leaves_it_spinning :
    ¬ Honest (run now [.enable, .slice false, .disable]) := by decide

theorem disabled_never_stops (n : Nat) :
    (run now ([.enable, .slice false, .disable] ++
      List.replicate n (.slice true))).spinning = true := by
  have stay : ∀ k, (List.replicate k (Event.slice true)).foldl
      (fun b e => now e b) ⟨false, false, true⟩ = ⟨false, false, true⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, now] using ih
  unfold run
  rw [List.foldl_append]
  exact congrArg Buffer.spinning (stay n)

/-- **The old rule fails**: after a new major mode the next slice starts the spinner,
and every later slice leaves it running. -/
theorem major_mode_spins_for_ever (n : Nat) :
    (run now ([.enable, .major, .slice true] ++
      List.replicate n (.slice true))).spinning = true := by
  have stay : ∀ k, (List.replicate k (Event.slice true)).foldl
      (fun b e => now e b) ⟨false, true, true⟩ = ⟨false, true, true⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, now] using ih
  unfold run
  rw [List.foldl_append]
  exact congrArg Buffer.spinning (stay n)

theorem fixed_keeps_honest (e : Event) (b : Buffer) (h : Honest b) :
    Honest (fixed e b) := by
  obtain ⟨mode, listed, spinning⟩ := b
  revert h
  cases e with
  | slice f => cases f <;> cases mode <;> cases listed <;> cases spinning <;> decide
  | _ => cases mode <;> cases listed <;> cases spinning <;> decide

/-- **B1**: after any sequence of events the mark is on only while indexing. -/
theorem fixed_honest (events : List Event) : Honest (run fixed events) := by
  have general : ∀ (es : List Event) (b : Buffer), Honest b →
      Honest (es.foldl (fun b e => fixed e b) b) := by
    intro es
    induction es with
    | nil => intro b h; exact h
    | cons e es ih => intro b h; exact ih _ (fixed_keeps_honest e b h)
  exact general events start (by decide)

/-- **B2**: a slice that stops short leaves the mark on, so work that goes on
is shown. -/
theorem fixed_shows_unfinished (b : Buffer) (hl : b.listed = true)
    (hm : b.mode = true) : (fixed (.slice false) b).spinning = true := by
  simp [fixed, hl, hm]

/-! ## Where the mark and `Narrow` land

Columns: state block, branch, name, then the loader, the busy mark and
`Narrow`. -/

structure Line where
  base : Composition.Width.Line
  busy : Nat
  narrow : Nat

/-- The columns set aside before the name and the branch get any. -/
def reserved (l : Line) : Nat := l.base.loader + l.busy + l.narrow

/-- The same line with all three counted as the loader: `Width.Design` then
sets their room aside. -/
def joined (l : Line) : Composition.Width.Line := { l.base with loader := reserved l }

open Composition.Width in
def lineEnd (l : Line) (width : Nat) : Nat := Design.loaderEnd (joined l) width

/-- **B3**: all of them are seen whenever the state block, the state marks and
they fit at all. -/
theorem all_seen (l : Line) (width : Nat) (has : 0 < reserved l)
    (h : l.base.block + 1 + l.base.mark + reserved l ≤ width) :
    lineEnd l width ≤ width :=
  Composition.Width.Design.loader_seen (joined l) width has h

/-- **B4**: a line that fitted whole is not cut. -/
theorem unchanged_when_it_fits (l : Line) (width : Nat)
    (h : Composition.Width.LoaderSeen (joined l) width) :
    Composition.Width.Design.branchColumns (joined l) width
        = Composition.Width.branchColumns (joined l) width ∧
      Composition.Width.Design.nameColumns (joined l) width
        = Composition.Width.nameColumns (joined l) width :=
  Composition.Width.Design.unchanged_when_it_fits (joined l) width h

/-- With neither, only the loader has room set aside, as before. -/
theorem idle_is_today (l : Line) (width : Nat) (hb : l.busy = 0)
    (hn : l.narrow = 0) :
    lineEnd l width = Composition.Width.Design.loaderEnd l.base width := by
  have h : joined l = l.base := by simp [joined, reserved, hb, hn]
  rw [lineEnd, h]

/-- **The old line fails**: the mark followed the name as a lighter, with no room set
aside for it, so a branch and a long name pushed it off a 60 column window. -/
theorem lighter_is_cut_off (lighter : Nat) :
    60 < Composition.Width.loaderEnd ⟨10, 16, 30, 0, 0, 2⟩ 60 + lighter := by
  have h : Composition.Width.loaderEnd ⟨10, 16, 30, 0, 0, 2⟩ 60 = 61 := by decide
  omega

/-- A trap for the Lisp: `"%n"` is two characters and draws as seven columns
(`" Narrow"`).  Reserving what the string measures pushes it off. -/
theorem measuring_the_directive_cuts_it :
    let reservedTwo := Composition.Width.Design.nameColumns ⟨10, 0, 60, 0, 2, 0⟩ 30
    30 < 10 + reservedTwo + 7 := by decide

end Tuned.ModelineBusy
