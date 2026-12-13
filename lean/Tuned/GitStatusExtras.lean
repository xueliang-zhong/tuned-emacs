/-
# Sections that arrive after the Git status is on screen

Spec for stash, unpushed, unpulled and the `Merge:` line.  The status waits for its four
reads only; each extra section has its own read and is drawn when it answers.
`tuned-git-status--extra-answer` and `tuned-git-status--render` implement it.

The properties, after any order of refreshes and answers:

1. the first paint never waits for an extra read;
2. no section on screen is ever replaced by an older answer;
3. a refresh never takes a section off the screen while it reloads;
4. once every read of the newest load has answered, all of the screen is from
   that load.

The obvious design, "the render clears the buffer and each extra appends
itself", fails 3: see `naive_drops_a_section`.
-/

namespace Tuned.GitStatusExtras

/-- stash, unpushed, unpulled, merge -/
abbrev Kind := Fin 4

structure State where
  next : Nat
  /-- The newest load. -/
  cur : Nat
  /-- The load whose head and files are on screen. -/
  core : Option Nat
  /-- The load each extra section's last accepted answer came from. -/
  cache : Kind → Option Nat
  /-- The load each extra section on screen came from. -/
  shown : Kind → Option Nat

def start : State := ⟨1, 0, none, fun _ => none, fun _ => none⟩

inductive Event where
  | load
  /-- all four core reads of load `n` have answered -/
  | core (n : Nat)
  /-- the read for extra `k` of load `n` answers -/
  | extra (k : Kind) (n : Nat)

def set (f : Kind → Option Nat) (k : Kind) (v : Nat) : Kind → Option Nat :=
  fun j => if j = k then some v else f j

def step (s : State) : Event → State
  | .load => { s with next := s.next + 1, cur := s.next }
  | .core n =>
      if n = s.cur then { s with core := some n, shown := s.cache } else s
  | .extra k n =>
      if n = s.cur then
        { s with cache := set s.cache k n,
                 shown := if s.core.isSome then set s.shown k n else s.shown }
      else s

def run (s : State) (events : List Event) : State := events.foldl step s

structure Inv (s : State) : Prop where
  fresh : s.cur < s.next
  cached : ∀ k g, s.cache k = some g → g ≤ s.cur
  cored : ∀ g, s.core = some g → g ≤ s.cur
  screen : ∀ k, s.shown k = if s.core.isSome then s.cache k else none

theorem inv_start : Inv start := by
  refine ⟨by decide, ?_, ?_, fun _ => rfl⟩ <;> simp [start]

theorem inv_step (s : State) (e : Event) (h : Inv s) : Inv (step s e) := by
  obtain ⟨hf, hc, ho, hs⟩ := h
  cases e with
  | load =>
      refine ⟨Nat.lt_succ_self _, ?_, ?_, hs⟩
      · intro k g hg; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hc k g hg) hf)
      · intro g hg; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ho g hg) hf)
  | core n =>
      simp only [step]
      split
      · rename_i hn
        refine ⟨hf, hc, ?_, fun _ => rfl⟩
        intro g hg; cases hg; exact Nat.le_of_eq hn
      · exact ⟨hf, hc, ho, hs⟩
  | extra k n =>
      simp only [step]
      split
      · rename_i hn
        refine ⟨hf, ?_, ho, ?_⟩
        · intro j g hg
          simp only [set] at hg
          split at hg
          · cases hg; exact Nat.le_of_eq hn
          · exact hc j g hg
        · intro j
          dsimp only
          cases hcore : s.core with
          | none => simpa [hcore] using hs j
          | some c => simp [set, hs j, hcore]
      · exact ⟨hf, hc, ho, hs⟩

theorem inv_run (es : List Event) (s : State) (h : Inv s) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih _ (inv_step s e h)

/-- 1. The core reads alone put the newest load on screen. -/
theorem first_paint_needs_no_extra (s : State) :
    (step s (.core s.cur)).core = some s.cur := by
  simp [step]

/-- 2 and 3. A section on screen stays, and only moves to a newer load. -/
theorem never_back_never_gone (s : State) (e : Event) (h : Inv s)
    (k : Kind) (g : Nat) (hg : s.shown k = some g) :
    ∃ g', (step s e).shown k = some g' ∧ g ≤ g' := by
  have hs := h.screen k
  rw [hg] at hs
  cases hcore : s.core with
  | none => simp [hcore] at hs
  | some c =>
      have hcache : s.cache k = some g := by simpa [hcore] using hs.symm
      have le := h.cached k g hcache
      cases e with
      | load => exact ⟨g, hg, Nat.le_refl _⟩
      | core n =>
          by_cases hn : n = s.cur
          · exact ⟨g, by simp [step, hn, hcache], Nat.le_refl _⟩
          · exact ⟨g, by simp [step, hn, hg], Nat.le_refl _⟩
      | extra j n =>
          by_cases hn : n = s.cur
          · by_cases hj : k = j
            · exact ⟨s.cur, by simp [step, hn, hcore, set, hj], le⟩
            · exact ⟨g, by simp [step, hn, hcore, set, hj, hg], Nat.le_refl _⟩
          · exact ⟨g, by simp [step, hn, hg], Nat.le_refl _⟩

/-- Events with no new load among them. -/
def NoLoad (es : List Event) : Prop := ∀ e ∈ es, e ≠ .load

theorem cur_stays (s : State) (es : List Event) (h : NoLoad es) :
    (run s es).cur = s.cur := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
      have he : (step s e).cur = s.cur := by
        cases e with
        | load => exact absurd rfl (h .load (by simp))
        | core n => simp only [step]; split <;> rfl
        | extra k n => simp only [step]; split <;> rfl
      show (run (step s e) rest).cur = s.cur
      rw [ih (step s e) (fun x hx => h x (by simp [hx])), he]

theorem cache_kept (es : List Event) (s : State) (h : NoLoad es) (k : Kind)
    (hk : s.cache k = some s.cur ∨ .extra k s.cur ∈ es) :
    (run s es).cache k = some s.cur := by
  induction es generalizing s with
  | nil => simpa [run] using hk
  | cons e rest ih =>
      have hrest : NoLoad rest := fun x hx => h x (by simp [hx])
      have hcur : (step s e).cur = s.cur := cur_stays s [e] (by
        intro x hx; exact h x (by simp at hx; simp [hx]))
      have key : (step s e).cache k = some s.cur ∨ .extra k s.cur ∈ rest := by
        cases e with
        | load => exact absurd rfl (h .load (by simp))
        | core n =>
            rcases hk with hk | hk
            · left; simp only [step]; split <;> exact hk
            · right; simpa using hk
        | extra j n =>
            rcases hk with hk | hk
            · left
              simp only [step]
              split
              · rename_i hn; simp only [set]; split
                · simp [hn]
                · exact hk
              · exact hk
            · rcases List.mem_cons.mp hk with hk | hk
              · cases hk; left; simp [step, set]
              · exact .inr hk
      have := ih (step s e) hrest (by rw [hcur]; exact key)
      rw [hcur] at this
      exact this

theorem core_kept (es : List Event) (s : State) (h : NoLoad es)
    (hk : s.core = some s.cur ∨ .core s.cur ∈ es) :
    (run s es).core = some s.cur := by
  induction es generalizing s with
  | nil => simpa [run] using hk
  | cons e rest ih =>
      have hrest : NoLoad rest := fun x hx => h x (by simp [hx])
      have hcur : (step s e).cur = s.cur := cur_stays s [e] (by
        intro x hx; exact h x (by simp at hx; simp [hx]))
      have key : (step s e).core = some s.cur ∨ .core s.cur ∈ rest := by
        cases e with
        | load => exact absurd rfl (h .load (by simp))
        | core n =>
            rcases hk with hk | hk
            · left; simp only [step]; split
              · rename_i hn; simp [hn]
              · exact hk
            · rcases List.mem_cons.mp hk with hk | hk
              · cases hk; left; simp [step]
              · exact .inr hk
        | extra j n =>
            rcases hk with hk | hk
            · left; simp only [step]; split <;> exact hk
            · right; simpa using hk
      have := ih (step s e) hrest (by rw [hcur]; exact key)
      rw [hcur] at this
      exact this

/-- 4. In any order of answers, the screen ends up wholly on the newest load. -/
theorem converges (s : State) (h : Inv s) (es : List Event) (hn : NoLoad es)
    (hcore : .core s.cur ∈ es) (hall : ∀ k, .extra k s.cur ∈ es) :
    (run s es).core = some s.cur ∧ ∀ k, (run s es).shown k = some s.cur := by
  have c := core_kept es s hn (.inr hcore)
  refine ⟨c, fun k => ?_⟩
  rw [(inv_run es s h).screen k, c]
  exact cache_kept es s hn k (.inr (hall k))

/-! ## The design without a cache -/

def naiveStep (s : State) : Event → State
  | .core n =>
      if n = s.cur then { s with core := some n, shown := fun _ => none } else s
  | e => step s e

/-- A refresh takes the section away until its read answers again. -/
theorem naive_drops_a_section :
    let before := [Event.load, .core 1, .extra 0 1].foldl naiveStep start
    let after := [Event.load, .core 2].foldl naiveStep before
    before.shown 0 = some 1 ∧ after.shown 0 = none := by
  decide

/-! ## No commit is listed twice

`Unpushed commits` and `Recent commits` both read from `HEAD`.  Recent leaves
out what Unpushed lists, and reads far enough to still fill itself. -/

def recent (n : Nat) (log unpushed : List Nat) : List Nat :=
  (log.filter fun c => !unpushed.contains c).take n

theorem never_listed_twice (n c : Nat) (log unpushed : List Nat)
    (h : c ∈ recent n log unpushed) : c ∉ unpushed := by
  have := (List.mem_filter.mp (List.mem_of_mem_take h)).2
  simpa using this

theorem mem_take_succ (c : Nat) :
    ∀ (l : List Nat) (n : Nat), c ∈ l.take n → c ∈ l.take (n + 1) := by
  intro l
  induction l with
  | nil => intro n h; simp at h
  | cons a rest ih =>
      intro n h
      cases n with
      | zero => simp at h
      | succ n =>
          rw [List.take_succ_cons] at h ⊢
          rcases List.mem_cons.mp h with h | h
          · exact List.mem_cons.mpr (.inl h)
          · exact List.mem_cons.mpr (.inr (ih n h))

theorem kept_by_filter (p : Nat → Bool) (c : Nat) (hp : p c = true) :
    ∀ (l : List Nat) (n : Nat), c ∈ l.take n → c ∈ (l.filter p).take n := by
  intro l
  induction l with
  | nil => intro n h; simp at h
  | cons a rest ih =>
      intro n h
      cases n with
      | zero => simp at h
      | succ n =>
          rw [List.take_succ_cons] at h
          rcases List.mem_cons.mp h with rfl | h
          · simp [hp]
          · cases ha : p a with
            | true => simp [ha, ih n h]
            | false =>
                have := ih n h
                simp only [List.filter_cons, ha]
                exact mem_take_succ c _ n this

/-- Every commit that was among the newest `n` is still in one of the two. -/
theorem nothing_is_lost (n c : Nat) (log unpushed : List Nat)
    (h : c ∈ log.take n) : c ∈ unpushed ∨ c ∈ recent n log unpushed := by
  by_cases hc : c ∈ unpushed
  · exact .inl hc
  · exact .inr (kept_by_filter _ c (by simpa using hc) log n h)

end Tuned.GitStatusExtras
