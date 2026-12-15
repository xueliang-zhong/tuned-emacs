/-
# `tuned-git-log.el`: a file's log, drawn while git is still printing

`SPC g l` shows the buffer at once and draws each commit as it arrives.  The
pipe cuts the output anywhere, and a newer run may replace an older one whose
last output is still to come.

What must hold, and is proved:

* however the output is cut into chunks, the lines drawn are the lines of the
  whole output (`chunking_is_irrelevant`);
* what is on screen before the end is already right: it is a prefix of what
  will be there (`drawn_is_a_prefix`), so no half line is ever shown;
* printing lines and reading them back gives the same lines
  (`lines_round_trip`);
* output of an older run changes nothing (`stale_events_change_nothing`), and
  the finished screen is the newest run's output alone
  (`the_newest_run_is_shown`).  Without the run check an old chunk lands in
  the new log (`unguarded_shows_old_output`).
-/

namespace Tuned.GitLog

abbrev Str := List Char

/-! ## Lines from chunks -/

structure Acc where
  lines : List Str
  pending : Str
deriving DecidableEq, Repr

def push (a : Acc) (c : Char) : Acc :=
  if c = '\n' then ⟨a.lines ++ [a.pending], []⟩ else ⟨a.lines, a.pending ++ [c]⟩

def feed (a : Acc) (chunk : Str) : Acc := chunk.foldl push a

/-- At the end, a last line without its newline is a line too. -/
def flush (a : Acc) : List Str :=
  if a.pending = [] then a.lines else a.lines ++ [a.pending]

def linesOf (text : Str) : List Str := flush (feed ⟨[], []⟩ text)

theorem feed_append (a : Acc) (s t : Str) : feed a (s ++ t) = feed (feed a s) t := by
  simp [feed, List.foldl_append]

theorem feed_chunks (a : Acc) (chunks : List Str) :
    chunks.foldl feed a = feed a chunks.flatten := by
  induction chunks generalizing a with
  | nil => rfl
  | cons c cs ih => simp [ih, feed_append]

/-- **Where the pipe cuts does not matter.** -/
theorem chunking_is_irrelevant (chunks : List Str) :
    flush (chunks.foldl feed ⟨[], []⟩) = linesOf chunks.flatten := by
  rw [feed_chunks]; rfl

theorem feed_grows (a : Acc) (s : Str) : a.lines <+: (feed a s).lines := by
  induction s generalizing a with
  | nil => exact List.prefix_refl _
  | cons c s ih =>
    refine List.IsPrefix.trans ?_ (ih (push a c))
    unfold push
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

/-- **Nothing drawn is ever taken back.** -/
theorem drawn_is_a_prefix (seen rest : Str) :
    (feed ⟨[], []⟩ seen).lines <+: linesOf (seen ++ rest) := by
  unfold linesOf
  rw [feed_append]
  refine List.IsPrefix.trans (feed_grows _ rest) ?_
  unfold flush
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem feed_line (ls : List Str) (p l : Str) (h : '\n' ∉ l) :
    feed ⟨ls, p⟩ l = ⟨ls, p ++ l⟩ := by
  induction l generalizing p with
  | nil => simp [feed]
  | cons c l ih =>
    have hc : c ≠ '\n' := fun e => h (by simp [e])
    have hl : '\n' ∉ l := fun m => h (List.mem_cons_of_mem _ m)
    have : feed ⟨ls, p⟩ (c :: l) = feed ⟨ls, p ++ [c]⟩ l := by
      simp [feed, push, hc]
    rw [this, ih _ hl]
    simp

def printed (ls : List Str) : Str := (ls.map (· ++ ['\n'])).flatten

theorem feed_printed (done ls : List Str) (h : ∀ l ∈ ls, '\n' ∉ l) :
    feed ⟨done, []⟩ (printed ls) = ⟨done ++ ls, []⟩ := by
  induction ls generalizing done with
  | nil => simp [printed, feed]
  | cons l ls ih =>
    have e : printed (l :: ls) = l ++ (['\n'] ++ printed ls) := by simp [printed]
    have nl : feed ⟨done, l⟩ ['\n'] = ⟨done ++ [l], []⟩ := by simp [feed, push]
    rw [e, feed_append, feed_line _ _ _ (h l (by simp)), List.nil_append, feed_append, nl,
      ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem lines_round_trip (ls : List Str) (h : ∀ l ∈ ls, '\n' ∉ l) :
    linesOf (printed ls) = ls := by
  simp [linesOf, feed_printed [] ls h, flush]

/-! ## Runs that replace each other -/

inductive Event where
  /-- `SPC g l`, or a refresh: a new run and an empty log -/
  | start
  | chunk (run : Nat) (text : Str)
  | done (run : Nat)

structure Screen where
  run : Nat
  acc : Acc
  finished : Bool
deriving DecidableEq, Repr

def step (s : Screen) : Event → Screen
  | .start => ⟨s.run + 1, ⟨[], []⟩, false⟩
  | .chunk r text =>
    if r = s.run ∧ s.finished = false then { s with acc := feed s.acc text } else s
  | .done r =>
    if r = s.run ∧ s.finished = false then
      { s with acc := ⟨flush s.acc, []⟩, finished := true }
    else s

def run (s : Screen) (es : List Event) : Screen := es.foldl step s

def stale (now : Nat) : Event → Bool
  | .start => false
  | .chunk r _ => r != now
  | .done r => r != now

theorem stale_events_change_nothing (s : Screen) (e : Event) (h : stale s.run e = true) :
    step s e = s := by
  cases e <;> simp [stale] at h <;> simp [step, h]

/-- The output of the current run, in the order it came. -/
def chunksOf (now : Nat) : List Event → List Str
  | [] => []
  | .chunk r text :: es => if r = now then text :: chunksOf now es else chunksOf now es
  | _ :: es => chunksOf now es

/-- Neither a new run nor the end of this one. -/
def during (now : Nat) : Event → Bool
  | .start => false
  | .chunk _ _ => true
  | .done r => r != now

theorem run_during (s : Screen) (es : List Event) (hf : s.finished = false)
    (h : ∀ e ∈ es, during s.run e = true) :
    run s es = { s with acc := (chunksOf s.run es).foldl feed s.acc } := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hes : ∀ e ∈ es, during s.run e = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases e with
    | start => simp [during] at he
    | chunk r text =>
      by_cases hr : r = s.run
      · have : step s (.chunk r text) = { s with acc := feed s.acc text } := by
          simp [step, hr, hf]
        show run (step s (.chunk r text)) es = _
        rw [this, ih ({ s with acc := feed s.acc text } : Screen) hf hes]
        simp [chunksOf, hr]
      · have : step s (.chunk r text) = s := by simp [step, hr]
        show run (step s (.chunk r text)) es = _
        rw [this, ih (s : Screen) hf hes]
        simp [chunksOf, hr]
    | done r =>
      have hr : r ≠ s.run := by simpa [during] using he
      have : step s (.done r) = s := by simp [step, hr]
      show run (step s (.done r)) es = _
      rw [this, ih (s : Screen) hf hes]
      simp [chunksOf]

/-- **The finished log is the newest run's output and nothing else**, whatever
older runs still send. -/
theorem the_newest_run_is_shown (s : Screen) (es : List Event)
    (h : ∀ e ∈ es, during (s.run + 1) e = true) :
    (run s (.start :: es ++ [.done (s.run + 1)])).acc.lines =
      linesOf (chunksOf (s.run + 1) es).flatten := by
  have hs : step s .start = ⟨s.run + 1, ⟨[], []⟩, false⟩ := rfl
  have h1 := run_during ⟨s.run + 1, ⟨[], []⟩, false⟩ es rfl h
  unfold run at h1 ⊢
  rw [List.cons_append, List.foldl_cons, List.foldl_append, hs, h1]
  simp [step, chunking_is_irrelevant]

/-- Without the run check. -/
def unguarded (s : Screen) : Event → Screen
  | .chunk _ text => { s with acc := feed s.acc text }
  | e => step s e

theorem unguarded_shows_old_output :
    ([Event.start, .start, .chunk 1 ['o', '\n'], .chunk 2 ['n', '\n']].foldl
        unguarded ⟨0, ⟨[], []⟩, false⟩).acc.lines = [['o'], ['n']] := by
  decide

end Tuned.GitLog
