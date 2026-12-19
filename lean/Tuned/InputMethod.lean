/-
# Chinese input: pyim, Evil and the macOS input source

Two input methods can read a key in the author's configuration
(`configs/xueliang-input.el`):

* pyim, an Emacs input method, on or off per buffer (`current-input-method`),
  turned on and off by F2 (`xueliang-toggle-chinese-input`) or `C-\`;
* the macOS input source, one for the whole application, switched by the user
  (Ctrl-Space, the menu bar), by `macism` from Emacs, and by the
  `ime-app-switch` daemon
  when Emacs becomes the frontmost application (it restores a source the user
  picked in Emacs, else British).

Evil remembers the input method of a buffer in `evil-input-method` and turns
it on only in the states declared with `:input-method t` (insert, replace and
Emacs state).  `xueliang-pyim-english-p` lets pyim compose only in insert and
replace state, outside the minibuffer and isearch.

## Specification

* P1 nothing turns pyim on behind the user's back: in a buffer where F2 /
  `C-\` were never pressed, pyim never reads a key, whatever the Evil states,
  the idle preload, `evil-local-mode` and the minibuffer did.
* P2 the key works: after F2, pyim reads the keys in insert and replace state,
  and only there.
* P3 F2 says what it did: its message is the choice that F2 made, also in
  normal state, where the choice shows only at the next `i`.
* S1 Emacs never selects a CJK source: every Emacs-side event leaves the macOS
  source as it was or selects British.
* S2 a CJK macOS source in a buffer that is not in insert or replace state was
  picked by the user there: leaving insert or replace state, by any key or by
  selecting another window, goes back to British.
* S4 Emacs asks macOS to select a source only to change it: each such call
  shows macOS's input-source bubble at the cursor (the blue "A"), so a call
  that selects British over British is one bubble too many.
* S3 the two never read the same key, and in normal state neither reads it
  unless the user picked the macOS source there.

The old code fails P1 (`old_preload_pops`), P3 (`old_f2_says_english`) and S2
(`old_window_keeps_cjk`, `old_replace_keeps_cjk`); see lean/FINDINGS.md §21.

The model takes as given what the proofs cannot see: Evil's and pyim's code as
read in evil-core.el (MELPA, as lisp/tuned-early.el pins it; the stable
1.15.0 does not copy the input method into `evil-input-method` when
`evil-local-mode` comes on) and pyim.el 5.3.6 (`activate`, `deactivate`, `change`,
`toggle`), that nothing else calls `activate-input-method` in a user buffer,
that Emacs's state does not change while another application is in front, and
that the daemon has seen each switch (it polls every 100 ms).  The `macism`
switch is asynchronous: keys typed in the 75 ms after it go to the old source.
tests/tuned-input-method-tests.el runs the same sequences on real Evil and
pyim.
-/

namespace Tuned.InputMethod

/-! ## One buffer: pyim and Evil -/

/-- `evil-state`; `off` is a buffer without `evil-local-mode`, such as the
minibuffer. -/
inductive St | off | normal | insert | replace | emacs | visual | motion | operator
  deriving DecidableEq, Repr

/-- The states declared with `:input-method t` in evil-states.el. -/
def St.im : St → Bool
  | .insert | .replace | .emacs => true
  | _ => false

/-- The states where `xueliang-pyim-english-p` lets pyim compose. -/
def St.text : St → Bool
  | .insert | .replace => true
  | _ => false

structure Buf where
  st : St
  mini : Bool    -- `minibufferp`
  search : Bool  -- `isearch-mode`
  cur : Bool     -- `current-input-method` is "pyim"
  mem : Bool     -- `evil-input-method` is "pyim"
  /-- Not in Emacs: what the F2 / `C-\` presses in this buffer chose (for a
  minibuffer, the buffer it reads for). -/
  want : Bool
  deriving DecidableEq, Repr

def Buf.evilOn (b : Buf) : Bool := b.st != .off

/-- `xueliang-pyim-english-p`, with `evil-mode` on. -/
def english (b : Buf) : Bool := b.mini || b.search || !b.st.text

/-- pyim reads the next pinyin letter and shows its candidates. -/
def pops (b : Buf) : Bool := b.cur && !english b

/-- `activate-input-method "pyim"` with the hooks.  Evil's hook records it
and, in a state without `:input-method`, turns it straight off again with the
hooks bound to nil. -/
def activate (b : Buf) : Buf :=
  if b.cur then b
  else if b.evilOn then { b with cur := b.st.im, mem := true }
  else { b with cur := true }

/-- `deactivate-input-method`: hooks run only when an input method was on. -/
def deactivate (b : Buf) : Buf :=
  if b.cur then
    if b.evilOn then { b with cur := false, mem := false } else { b with cur := false }
  else b

/-- `evil-local-mode` off: `activate-input-method evil-input-method`, Evil's
hooks already removed. -/
def localOff (b : Buf) : Buf :=
  if b.evilOn then { b with st := .off, cur := b.mem } else b

/-- `evil-change-state`, hooks bound to nil.  It turns `evil-local-mode` on
first, which copies `current-input-method` into `evil-input-method`. -/
def change (s : St) (b : Buf) : Buf :=
  if s = .off then localOff b
  else
    let b := if b.evilOn then b else { b with mem := b.cur }
    if s.im then { b with st := s, cur := b.mem } else { b with st := s, cur := false }

/-- `toggle-input-method` under `evil--refresh-input-method`: in a state
without `:input-method` it toggles with `current-input-method` let-bound to
`evil-input-method`. -/
def toggle (b : Buf) : Buf :=
  let b' :=
    if b.evilOn && !b.st.im then
      let inner := if b.mem then deactivate { b with cur := true }
                   else activate { b with cur := false }
      { inner with cur := b.cur }
    else if b.cur then deactivate b else activate b
  { b' with want := !b.want }

/-- The old idle preload: activate and deactivate in the current buffer. -/
def preloadOld (b : Buf) : Buf := if b.cur then b else deactivate (activate b)

/-- A new buffer, in its initial state `s`. -/
def fresh (s : St) : Buf :=
  change s { st := .off, mini := false, search := false,
             cur := false, mem := false, want := false }

/-- A minibuffer read with `inherit-input-method`. -/
def minibuffer (parent : Buf) : Buf :=
  { st := .off, mini := true, search := false,
    cur := parent.cur, mem := false, want := parent.cur }

inductive Op | toggle | change (s : St) | preload
  deriving DecidableEq, Repr

def stepOld : Op → Buf → Buf
  | .toggle, b => toggle b
  | .change s, b => change s b
  | .preload, b => preloadOld b

/-- The new preload works in a temporary buffer: the user's are untouched. -/
def step : Op → Buf → Buf
  | .toggle, b => toggle b
  | .change s, b => change s b
  | .preload, b => b

def run (ops : List Op) (b : Buf) : Buf := ops.foldl (fun b o => step o b) b
def runOld (ops : List Op) (b : Buf) : Buf := ops.foldl (fun b o => stepOld o b) b

/-! ## P1 broken: the idle preload in normal state -/

/-- Three seconds idle in a buffer in normal state, then `i`: pyim is on,
though F2 was never pressed. -/
theorem old_preload_pops :
    let b := runOld [.preload, .change .insert] (fresh .normal)
    pops b = true ∧ b.want = false := by decide

/-! ## P1, P2: the invariant -/

/-- Evil remembers the user's choice; pyim is on exactly when the state takes
an input method and the user chose it. -/
def inv (b : Buf) : Bool :=
  if b.st == .off then b.cur == b.want
  else b.mem == b.want && b.cur == (b.st.im && b.want)

theorem inv_fresh (s : St) : inv (fresh s) = true := by
  cases s <;> decide

theorem inv_minibuffer (p : Buf) : inv (minibuffer p) = true := by
  simp [inv, minibuffer]

theorem inv_step (o : Op) (b : Buf) (h : inv b = true) : inv (step o b) = true := by
  obtain ⟨st, mini, search, cur, mem, want⟩ := b
  cases o with
  | toggle =>
    cases st <;> cases cur <;> cases mem <;> cases want <;> revert h <;>
      simp [inv, step, toggle, activate, deactivate, Buf.evilOn, St.im]
  | change s =>
    cases s <;> cases st <;> cases cur <;> cases mem <;> cases want <;> revert h <;>
      simp [inv, step, change, localOff, Buf.evilOn, St.im]
  | preload => exact h

theorem inv_run (ops : List Op) (b : Buf) (h : inv b = true) : inv (run ops b) = true := by
  induction ops generalizing b with
  | nil => exact h
  | cons o rest ih => exact ih (step o b) (inv_step o b h)

/-- Only F2 / `C-\` change the user's choice. -/
theorem want_step (o : Op) (b : Buf) :
    (step o b).want = (if o = .toggle then !b.want else b.want) := by
  obtain ⟨st, mini, search, cur, mem, want⟩ := b
  cases o with
  | toggle =>
    cases st <;> cases cur <;> cases mem <;>
      simp [step, toggle, activate, deactivate, Buf.evilOn, St.im]
  | change s =>
    cases s <;> cases st <;> simp [step, change, localOff, Buf.evilOn, St.im]
  | preload => simp [step]

theorem want_run (ops : List Op) (b : Buf) (h : ∀ o ∈ ops, o ≠ .toggle) :
    (run ops b).want = b.want := by
  induction ops generalizing b with
  | nil => rfl
  | cons o rest ih =>
    have ho : o ≠ .toggle := h o (by simp)
    show (run rest (step o b)).want = b.want
    rw [ih (step o b) (fun x hx => h x (by simp [hx])), want_step]
    simp [ho]

/-- pyim reads a key only where the user chose it. -/
theorem pops_needs_want (b : Buf) (h : inv b = true) (p : pops b = true) :
    b.want = true := by
  obtain ⟨st, mini, search, cur, mem, want⟩ := b
  cases st <;> cases cur <;> cases want <;> revert h p <;>
    simp [inv, pops, english, St.im, St.text]

/-- P1: in a buffer where F2 was never pressed, pyim never reads a key, after
any sequence of state changes and preloads.  Every prefix of a sequence is a
sequence, so this holds at every moment. -/
theorem never_without_f2 (s : St) (ops : List Op) (h : ∀ o ∈ ops, o ≠ .toggle) :
    pops (run ops (fresh s)) = false := by
  cases hp : pops (run ops (fresh s)) with
  | false => rfl
  | true =>
    have hw := pops_needs_want _ (inv_run ops _ (inv_fresh s)) hp
    rw [want_run ops _ h] at hw
    cases s <;> simp [fresh, change, localOff, Buf.evilOn, St.im] at hw

/-- P1 in the minibuffer: never, even when it inherits pyim. -/
theorem minibuffer_never_pops (p : Buf) : pops (minibuffer p) = false := by
  simp [pops, english, minibuffer]

/-- P1 in isearch (Evil's search turns pyim on for its duration). -/
theorem search_never_pops (b : Buf) (c : Bool) :
    pops { b with search := true, cur := c } = false := by
  simp [pops, english]

/-- P2: chosen, in insert or replace state, outside the minibuffer and
isearch, pyim reads the keys; in every other state it does not. -/
theorem pops_iff (b : Buf) (h : inv b = true) :
    pops b = (b.want && b.st.text && !b.mini && !b.search) := by
  obtain ⟨st, mini, search, cur, mem, want⟩ := b
  cases st <;> cases cur <;> cases mem <;> cases want <;> cases mini <;>
    cases search <;> revert h <;> simp [inv, pops, english, St.im, St.text]

/-! ## P3: what F2 says -/

/-- The old message: `current-input-method` after the toggle. -/
def reportOld (b : Buf) : Bool := b.cur

/-- `xueliang-chinese-input-p`: `evil-input-method` in a state without
`:input-method`, else `current-input-method`. -/
def report (b : Buf) : Bool := if b.evilOn && !b.st.im then b.mem else b.cur

/-- F2 in normal state said "English" while it turned Chinese on for the next
`i`. -/
theorem old_f2_says_english :
    let b := toggle (fresh .normal)
    reportOld b = false ∧ b.want = true ∧ pops (change .insert b) = true := by
  decide

theorem report_is_want (b : Buf) (h : inv b = true) : report b = b.want := by
  obtain ⟨st, mini, search, cur, mem, want⟩ := b
  cases st <;> cases cur <;> cases mem <;> cases want <;> revert h <;>
    simp [inv, report, Buf.evilOn, St.im]

/-! ## The macOS input source -/

structure Sys where
  cjk : Bool    -- the selected source is not British
  front : Bool  -- Emacs is the frontmost application
  text : Bool   -- the selected window's buffer is in insert or replace state
  memo : Bool   -- `ime-app-switch` remembers a CJK source picked in Emacs
  /-- Not in Emacs: the user picked the CJK source in Emacs while the
  selected buffer was in no text state, and nothing went back to British. -/
  chose : Bool
  deriving DecidableEq, Repr

inductive Ev
  /-- The user picks a source (Ctrl-Space, the menu bar), in any application. -/
  | pick (cjk : Bool)
  /-- ESC: Evil leaves insert or replace state, and the exit hook runs
  `macism`.  (Karabiner-Elements is installed but stopped: its ESC rule does
  not run.) -/
  | esc
  /-- Leaving insert (`fromReplace` false) or replace state without ESC:
  `fd`, `C-[`, a command. -/
  | leave (fromReplace : Bool)
  /-- Entering insert or replace state. -/
  | enter
  /-- Selecting another window, whose buffer is in a text state or not. -/
  | win (text : Bool)
  /-- F2 turning Chinese on: `macism` selects British. -/
  | f2
  | away
  | back
  deriving DecidableEq, Repr

/-- British, as the daemon sees it at its next poll. -/
def british (s : Sys) : Sys := { s with cjk := false, memo := false, chose := false }

/-- Shared by both versions; `old` says which Emacs is running. -/
def sysStep (old : Bool) : Ev → Sys → Sys
  | .pick c, s =>
    if s.front then { s with cjk := c, memo := c, chose := c && !s.text }
    else { s with cjk := c }
  | .back, s => { s with front := true, cjk := s.memo }
  | .away, s => { s with front := false }
  | e, s =>
    if !s.front then s else
    match e with
    | .esc => { british s with text := false }
    | .leave r =>
      -- The old code switched only on leaving insert state.
      if old && r then { s with text := false } else { british s with text := false }
    | .enter => { s with text := true }
    | .win t =>
      if !old && s.text && !t then { british s with text := t } else { s with text := t }
    | .f2 => british s
    | _ => s

def sysRun (old : Bool) (evs : List Ev) (s : Sys) : Sys :=
  evs.foldl (fun s e => sysStep old e s) s

def sysInv (s : Sys) : Bool :=
  (!s.front || s.cjk == s.memo) && (!s.memo || s.text || s.chose) &&
    (!(s.front && s.cjk) || s.text || s.chose)

def start : Sys := { cjk := false, front := true, text := false, memo := false, chose := false }

/-- S2 broken: insert state, the user picks Pinyin, then `C-w l` to a window in
normal state: the system input method reads the normal-state keys. -/
theorem old_window_keeps_cjk :
    let s := sysRun true [.enter, .pick true, .win false] start
    s.front && s.cjk && !s.text && !s.chose = true := by decide

/-- S2 broken: `R`, Pinyin, then `fd`: replace state had no hook. -/
theorem old_replace_keeps_cjk :
    let s := sysRun true [.enter, .pick true, .leave true] start
    s.front && s.cjk && !s.text && !s.chose = true := by decide

theorem sysInv_step (e : Ev) (s : Sys) (h : sysInv s = true) :
    sysInv (sysStep false e s) = true := by
  obtain ⟨cjk, front, text, memo, chose⟩ := s
  cases e with
  | pick c =>
    cases c <;> cases cjk <;> cases front <;> cases text <;> cases memo <;>
      cases chose <;> revert h <;> decide
  | leave r =>
    cases r <;> cases cjk <;> cases front <;> cases text <;> cases memo <;>
      cases chose <;> revert h <;> decide
  | win t =>
    cases t <;> cases cjk <;> cases front <;> cases text <;> cases memo <;>
      cases chose <;> revert h <;> decide
  | _ =>
    cases cjk <;> cases front <;> cases text <;> cases memo <;>
      cases chose <;> revert h <;> decide

theorem sysInv_run (evs : List Ev) (s : Sys) (h : sysInv s = true) :
    sysInv (sysRun false evs s) = true := by
  induction evs generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih (sysStep false e s) (sysInv_step e s h)

theorem picked_of_inv (s : Sys) (h : sysInv s = true) (hf : s.front = true)
    (hc : s.cjk = true) (ht : s.text = false) : s.chose = true := by
  obtain ⟨cjk, front, text, memo, chose⟩ := s
  cases cjk <;> cases front <;> cases text <;> cases memo <;> cases chose <;>
    revert h hf hc ht <;> decide

/-- S2: Emacs in front, a CJK source, the selected buffer in no text state:
the user picked that source there. -/
theorem cjk_outside_text_was_picked (evs : List Ev)
    (hf : (sysRun false evs start).front = true) (hc : (sysRun false evs start).cjk = true)
    (ht : (sysRun false evs start).text = false) :
    (sysRun false evs start).chose = true :=
  picked_of_inv _ (sysInv_run evs start (by decide)) hf hc ht

/-- S1: no Emacs-side event selects a CJK source.  Only the user (`pick`) and
the daemon restoring the user's pick (`back`) do. -/
theorem emacs_selects_only_british (old : Bool) (e : Ev) (s : Sys)
    (he : ∀ c, e ≠ .pick c) (hb : e ≠ .back) (on : (sysStep old e s).cjk = true) :
    s.cjk = true := by
  obtain ⟨cjk, front, text, memo, chose⟩ := s
  cases e with
  | pick c => exact absurd rfl (he c)
  | back => exact absurd rfl hb
  | away => exact on
  | leave r => cases old <;> cases r <;> cases front <;> simp_all [sysStep, british]
  | win t => cases old <;> cases t <;> cases text <;> cases front <;> simp_all [sysStep, british]
  | _ => cases front <;> simp_all [sysStep, british]

/-! ## S4: `macism` selects only to change the source -/

/-- The Emacs-side events that ask for British: the exit hooks of insert and
replace state, F2, and the window hook. -/
def asks (e : Ev) (s : Sys) : Bool :=
  s.front && match e with
  | .esc | .leave _ => s.text
  | .f2 => true
  | .win t => s.text && !t
  | _ => false

/-- The source `macism` finds when Emacs asks. -/
def seen (_e : Ev) (s : Sys) : Bool := s.cjk

/-- The old `xueliang-ime-english` selected whenever it was asked. -/
def selectsOld (e : Ev) (s : Sys) : Bool := asks e s

/-- `xueliang-ime-english` asks `macism` for the current source first. -/
def selects (e : Ev) (s : Sys) : Bool := asks e s && seen e s

/-- ESC from insert state with British already selected, the usual case
(Chinese is typed with pyim, which needs British), selected British over
British. -/
theorem old_selects_british_over_british :
    let s := sysStep false .enter start
    selectsOld .esc s = true ∧ seen .esc s = false := by decide

/-- S4: a selection by Emacs always changes the source, from CJK to British. -/
theorem selects_only_to_change (e : Ev) (s : Sys) (h : selects e s = true) :
    s.cjk = true ∧ (sysStep false e s).cjk = false := by
  obtain ⟨cjk, front, text, memo, chose⟩ := s
  cases e with
  | leave r => cases r <;> cases cjk <;> cases front <;> cases text <;>
      simp_all [selects, asks, seen, sysStep, british]
  | win t => cases t <;> cases cjk <;> cases front <;> cases text <;>
      simp_all [selects, asks, seen, sysStep, british]
  | _ => cases cjk <;> cases front <;> cases text <;>
      simp_all [selects, asks, seen, sysStep, british]

/-- And it still selects every time S2 needs it: asked with a CJK source,
Emacs selects British. -/
theorem selects_when_needed (e : Ev) (s : Sys) (ha : asks e s = true)
    (hc : seen e s = true) : selects e s = true := by
  simp [selects, ha, hc]


/-! ## S3: who reads a key -/

inductive Reader | macos | pyim | emacs
  deriving DecidableEq, Repr

/-- The macOS input method sees the key first; pyim gets what it commits,
which is no pinyin letter. -/
def reader (s : Sys) (b : Buf) : Reader :=
  if s.front && s.cjk then .macos else if pops b then .pyim else .emacs

/-- In the selected buffer, in a state other than insert and replace, a key is
a command, unless the user picked a CJK source there. -/
theorem commands_stay_commands (evs : List Ev) (b : Buf) (hb : inv b = true)
    (sel : (sysRun false evs start).text = b.st.text) (ht : b.st.text = false)
    (hc : (sysRun false evs start).chose = false) :
    reader (sysRun false evs start) b = .emacs := by
  have hp : pops b = false := by rw [pops_iff b hb, ht]; simp
  have hm : ((sysRun false evs start).front && (sysRun false evs start).cjk) = false := by
    cases hf : (sysRun false evs start).front <;> cases hk : (sysRun false evs start).cjk <;>
      simp
    exact absurd (cjk_outside_text_was_picked evs hf hk (sel.trans ht)) (by simp [hc])
  simp [reader, hm, hp]

/-- With the macOS source on British, F2's choice alone decides. -/
theorem british_then_pyim_decides (s : Sys) (b : Buf) (hb : inv b = true)
    (hs : s.cjk = false) :
    reader s b = (if b.want && b.st.text && !b.mini && !b.search then .pyim else .emacs) := by
  rw [reader, pops_iff b hb]
  simp [hs]

end Tuned.InputMethod
