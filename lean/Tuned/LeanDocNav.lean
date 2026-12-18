/-
# `K` inside a Lean documentation page

The Lisp is `../../lisp/tuned-lean-doc.el`.

`K` in a `.lean` file opens a page.  `K` on a word of that page opens the
page of that word in the same window, and a second key goes back.

## Goals

* N1 `K` on a page looks up in the toolchain of the page.
* N2 `K` on a word without documentation changes nothing on the screen.
* N3 Back undoes a `K`: the same page, with point where it was.
* N4 After any number of `K`s, as many backs return to the first page.
* N5 `K` on the word of the page itself adds nothing to the history.
* N6 `K` in a source file starts a new history.
* N7 After any sequence of commands, every page on screen or in the history
  has documentation, so back never shows an empty page.
* N8 After any sequence of commands, the whole history is of one toolchain.
* N9 An answer that was overtaken by a later `K` never replaces a page.
-/

namespace Tuned.LeanDocNav

abbrev Ver := Nat
abbrev Tok := List Char

structure Page where
  ver : Ver
  tok : Tok
  point : Nat
  deriving DecidableEq, Repr

structure State where
  cur : Option Page
  back : List Page
  pending : Option (Ver × Tok) -- a `K` in a source file that waits for its table
  deriving DecidableEq

def init : State := ⟨none, [], none⟩

inductive Event
  | ask (v : Ver) (tok : Tok)     -- `K` in a source file
  | arrive (v : Ver) (tok : Tok)  -- its table is there
  | follow (tok : Tok) (point : Nat) -- `K` on the page, point at `point`
  | goBack
  | close

-- `has v tok`: the table of `v` documents `tok`.
variable (has : Ver → Tok → Bool)

def step (s : State) : Event → State
  | .ask v tok => { s with pending := some (v, tok) }
  | .arrive v tok =>
      if s.pending = some (v, tok) then
        if has v tok then ⟨some ⟨v, tok, 0⟩, [], none⟩
        else { s with pending := none }
      else s
  | .follow tok point =>
      match s.cur with
      | none => s
      | some p =>
          if has p.ver tok = true ∧ tok ≠ p.tok then
            ⟨some ⟨p.ver, tok, 0⟩, { p with point := point } :: s.back, none⟩
          else { s with pending := none } -- the last `K` all the same
  | .goBack =>
      match s.back with
      | [] => s
      | p :: rest => ⟨some p, rest, none⟩
  | .close => init

def run (es : List Event) : State := es.foldl (step has) init

/-- **N1.** -/
theorem follow_keeps_toolchain (s : State) (p q : Page) (tok point)
    (hp : s.cur = some p) (hq : (step has s (.follow tok point)).cur = some q) :
    q.ver = p.ver := by
  simp only [step, hp] at hq
  split at hq
  · simp only [Option.some.injEq] at hq; rw [← hq]
  · simp at hq; rw [← hq]

/-- **N2 and N5.** -/
theorem follow_nothing (s : State) (p : Page) (tok point)
    (hp : s.cur = some p) (h : has p.ver tok = false ∨ tok = p.tok) :
    step has s (.follow tok point) = { s with pending := none } := by
  have : ¬ (has p.ver tok = true ∧ tok ≠ p.tok) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · rw [h] at h1; exact Bool.false_ne_true h1
    · exact h2 h
  simp only [step, hp, this, ite_false]

/-- **N3.** -/
theorem back_undoes_follow (s : State) (p : Page) (tok point)
    (hp : s.cur = some p) (h : has p.ver tok = true) (hne : tok ≠ p.tok) :
    step has (step has s (.follow tok point)) .goBack =
      ⟨some { p with point := point }, s.back, none⟩ := by
  simp [step, hp, h, hne]

/-- Each word of `path` leads on from the page before it. -/
def Leads (v : Ver) : Tok → List (Tok × Nat) → Prop
  | _, [] => True
  | here, (t, _) :: rest => has v t = true ∧ t ≠ here ∧ Leads v t rest

def follows (s : State) (path : List (Tok × Nat)) : State :=
  path.foldl (fun s f => step has s (.follow f.1 f.2)) s

def backs : Nat → State → State
  | 0, s => s
  | n + 1, s => backs n (step has s .goBack)

theorem backs_succ (n : Nat) (s : State) :
    backs has (n + 1) s = step has (backs has n s) .goBack := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

/-- **N4**: any path, however long and even with cycles, is walked back to
the page it started from, with the older history untouched. -/
theorem follows_then_backs (path : List (Tok × Nat)) (s : State) (p : Page)
    (hp : s.cur = some p) (h : Leads has p.ver p.tok path)
    (hn : path ≠ []) :
    ∃ q, backs has path.length (follows has s path) = ⟨some q, s.back, none⟩ ∧
      q.ver = p.ver ∧ q.tok = p.tok := by
  induction path generalizing s p with
  | nil => exact absurd rfl hn
  | cons f rest ih =>
      obtain ⟨t, pt⟩ := f
      obtain ⟨ht, hne, hrest⟩ := h
      have hs : step has s (.follow t pt) =
          ⟨some ⟨p.ver, t, 0⟩, { p with point := pt } :: s.back, none⟩ := by
        simp [step, hp, ht, hne]
      refine ⟨{ p with point := pt }, ?_, rfl, rfl⟩
      simp only [List.length_cons, follows, List.foldl_cons]
      rw [backs_succ, hs]
      cases hr : rest with
      | nil => rfl
      | cons g more =>
          obtain ⟨q, hq, hv, hk⟩ := ih
            ⟨some ⟨p.ver, t, 0⟩, { p with point := pt } :: s.back, none⟩
            ⟨p.ver, t, 0⟩ rfl hrest (by simp [hr])
          rw [hr] at hq
          unfold follows at hq
          rw [hq]
          -- One back left: it pops the page the path started from.
          rfl

/-- **N6.** -/
theorem arrive_starts_anew (s : State) (v tok) (h : has v tok = true) :
    step has (step has s (.ask v tok)) (.arrive v tok) =
      ⟨some ⟨v, tok, 0⟩, [], none⟩ := by
  simp [step, h]

/-- **N9**: after a `K` on the page, the answer of an older source `K` is
dropped. -/
theorem overtaken_answer_is_dropped (s : State) (p : Page)
    (hp : s.cur = some p) (tok point v old) :
    let s' := step has s (.follow tok point)
    step has s' (.arrive v old) = s' := by
  have h : (step has s (.follow tok point)).pending = none := by
    simp only [step, hp]; split <;> rfl
  have off : ∀ t : State, t.pending = none → step has t (.arrive v old) = t := by
    intro t ht; simp [step, ht]
  exact off _ h

/-! ## Any sequence of commands -/

/-- All pages are documented and of the toolchain `v`. -/
def All (v : Ver) (l : List Page) : Prop :=
  ∀ q ∈ l, q.ver = v ∧ has q.ver q.tok = true

structure Ok (s : State) : Prop where
  one : ∀ p, s.cur = some p → All has p.ver (p :: s.back)
  empty : s.cur = none → s.back = []

theorem step_ok (s : State) (e : Event) (h : Ok has s) : Ok has (step has s e) := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | ask v tok => exact ⟨h1, h2⟩
  | arrive v tok =>
      simp only [step]
      split
      · split
        · rename_i hh
          refine ⟨?_, by simp⟩
          intro p hp
          simp only [Option.some.injEq] at hp
          subst hp
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨rfl, hh⟩
        · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  | follow tok point =>
      simp only [step]
      split
      · exact ⟨h1, h2⟩
      · rename_i p hp
        split
        · rename_i hh
          refine ⟨?_, by simp⟩
          intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨rfl, hh.1⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact h1 p hp p (by simp)
          · exact h1 p hp q (List.mem_cons_of_mem _ hq)
        · exact ⟨h1, h2⟩
  | goBack =>
      simp only [step]
      split
      · exact ⟨h1, h2⟩
      · rename_i p rest hb
        cases hc : s.cur with
        | none => rw [h2 hc] at hb; simp at hb
        | some c =>
            have hall := h1 c hc
            have hp : p ∈ c :: s.back := by rw [hb]; simp
            refine ⟨?_, by simp⟩
            intro x hx
            simp only [Option.some.injEq] at hx
            subst hx
            intro q hq
            have hq' : q ∈ c :: s.back := by
              rw [hb]; exact List.mem_cons_of_mem _ hq
            exact ⟨(hall q hq').1.trans (hall p hp).1.symm, (hall q hq').2⟩
  | close => exact ⟨by simp [step, init], by simp [step, init]⟩

/-- **N7 and N8.** -/
theorem run_ok (es : List Event) : Ok has (run has es) := by
  have : ∀ s, Ok has s → Ok has (es.foldl (step has) s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (step_ok has s e h)
  exact this init ⟨by simp [init], by simp [init]⟩

end Tuned.LeanDocNav
