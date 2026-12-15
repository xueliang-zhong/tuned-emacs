import Tuned.GitGutter

/-
# Where `SPC g d` and `SPC g h` put point

`tuned-git-status-file-diff` asks the next render of the status view to go to
a file.  `tuned-git-gutter-next-hunk` goes to the next change.

* `SPC g d` lands on the file's unstaged diff, else the staged one, else its
  untracked line, else the untracked folder that holds it, never on anything
  else, and at the top when the file is not listed.
* That holds whatever refreshes come before the render.
* `SPC g h` moves strictly down, onto a sign.
* `SPC g h` has a stop at every change (`every_change_has_a_stop`).

The first versions failed the last three: a refresh took the aim, a file in a
new folder was not found, and a deletion mark glued the next change to it.
-/

namespace Tuned.GitLanding

open Tuned.GitGutter (Kind Hunk Op hunks walk signs signsOf target)

/-! ## The status view -/

inductive Status where
  | untracked
  | unstaged
  | staged
deriving DecidableEq, Repr

structure Entry where
  status : Status
  path : String
deriving DecidableEq, Repr

/-- The file lines of a status, in the order they are drawn. -/
def drawn (untracked unstaged staged : List String) : List Entry :=
  untracked.map (⟨.untracked, ·⟩) ++ unstaged.map (⟨.unstaged, ·⟩) ++
    staged.map (⟨.staged, ·⟩)

/-- `e` is an untracked folder that holds `path`. -/
def holds (e : Entry) (path : String) : Bool :=
  e.status == .untracked && e.path.toList.getLast? == some '/' &&
    e.path.toList.isPrefixOf path.toList

/-- What the render does with an aim at `path`: the unstaged entry, else the
last drawn entry of that path (the section list is newest first), else the
folder that holds it.  `none`: point goes to the top. -/
def land (path : String) (es : List Entry) : Option Entry :=
  match es.find? (fun e => e.status == .unstaged && e.path == path) with
  | some e => some e
  | none =>
    match es.reverse.find? (fun e => e.path == path) with
    | some e => some e
    | none => es.reverse.find? (fun e => holds e path)

theorem never_another_file (path : String) (es : List Entry) (e : Entry)
    (h : land path es = some e) : e ∈ es ∧ (e.path = path ∨ holds e path = true) := by
  unfold land at h
  split at h
  · rename_i a ha
    cases h
    have := List.find?_some ha
    simp at this
    exact ⟨List.mem_of_find?_eq_some ha, .inl this.2⟩
  · split at h
    · rename_i a ha
      cases h
      have := List.find?_some ha
      simp at this
      exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some ha), .inl this⟩
    · exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),
        .inr (List.find?_some h :)⟩

theorem unstaged_first (path : String) (u m s : List String) (h : path ∈ m) :
    land path (drawn u m s) = some ⟨.unstaged, path⟩ := by
  unfold land
  cases hf : (drawn u m s).find? (fun e => e.status == .unstaged && e.path == path) with
  | none =>
    have := List.find?_eq_none.mp hf ⟨.unstaged, path⟩ (by simp [drawn, h])
    simp at this
  | some e =>
    have := List.find?_some hf
    simp at this
    obtain ⟨st, p⟩ := e
    simp at this
    simp [this.1, this.2]

theorem no_unstaged (path : String) (u m s : List String) (h : path ∉ m) :
    (drawn u m s).find? (fun e => e.status == .unstaged && e.path == path) = none := by
  apply List.find?_eq_none.mpr
  intro e he
  simp [drawn] at he
  rcases he with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩
  · simp
  · simp
    intro e
    exact h (e ▸ ha)
  · simp

theorem then_staged (path : String) (u m s : List String) (hm : path ∉ m)
    (hs : path ∈ s) : land path (drawn u m s) = some ⟨.staged, path⟩ := by
  unfold land
  rw [no_unstaged path u m s hm]
  simp only [drawn, List.reverse_append]
  cases hf : (s.map (⟨Status.staged, ·⟩ : String → Entry)).reverse.find?
      (fun e => e.path == path) with
  | none =>
    have := List.find?_eq_none.mp hf ⟨.staged, path⟩ (by simp [hs])
    simp at this
  | some e =>
    have hp := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    simp at hp hmem
    obtain ⟨a, _, rfl⟩ := hmem
    simp at hp
    simp [List.find?_append, hf, hp]

theorem listed_is_found (path : String) (es : List Entry) (x : Entry)
    (hx : x ∈ es) (hp : x.path = path) : ∃ e, land path es = some e ∧ e.path = path := by
  unfold land
  split
  · rename_i a ha
    have := List.find?_some ha
    simp at this
    exact ⟨a, rfl, this.2⟩
  · split
    · rename_i a ha
      have := List.find?_some ha
      simp at this
      exact ⟨a, rfl, this⟩
    · rename_i hn
      have := List.find?_eq_none.mp hn x (List.mem_reverse.mpr hx)
      simp [hp] at this

theorem then_untracked (path : String) (u m s : List String) (hm : path ∉ m)
    (hs : path ∉ s) (hu : path ∈ u) :
    land path (drawn u m s) = some ⟨.untracked, path⟩ := by
  obtain ⟨e, he, hp⟩ := listed_is_found path (drawn u m s) ⟨.untracked, path⟩
    (by simp [drawn, hu]) rfl
  have hmem : e ∈ drawn u m s := by
    unfold land at he
    rw [no_unstaged path u m s hm] at he
    simp only at he
    split at he
    · rename_i a ha
      cases he
      exact List.mem_reverse.mp (List.mem_of_find?_eq_some ha)
    · exact List.mem_reverse.mp (List.mem_of_find?_eq_some he)
  rw [he]
  simp [drawn] at hmem
  rcases hmem with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · simp at hp; simp [hp]
  · simp at hp; exact absurd (hp ▸ ha) hm
  · simp at hp; exact absurd (hp ▸ ha) hs

/-- **A file in a new folder is found at the folder.** -/
theorem a_new_folder_is_found (path : String) (es : List Entry) (x : Entry)
    (hx : x ∈ es) (hh : holds x path = true) (hn : ∀ e ∈ es, e.path ≠ path) :
    ∃ e, land path es = some e ∧ holds e path = true := by
  have h1 : es.find? (fun e => e.status == .unstaged && e.path == path) = none := by
    apply List.find?_eq_none.mpr
    intro e he
    simp [hn e he]
  have h2 : es.reverse.find? (fun e => e.path == path) = none := by
    apply List.find?_eq_none.mpr
    intro e he
    simp [hn e (List.mem_reverse.mp he)]
  unfold land
  rw [h1, h2]
  cases h3 : es.reverse.find? (fun e => holds e path) with
  | none => exact absurd hh (List.find?_eq_none.mp h3 x (List.mem_reverse.mpr hx))
  | some e => exact ⟨e, rfl, (List.find?_some h3 :)⟩

theorem unlisted_lands_nowhere (path : String) (es : List Entry)
    (h : ∀ e ∈ es, e.path ≠ path ∧ holds e path = false) : land path es = none := by
  cases hl : land path es with
  | none => rfl
  | some e =>
    obtain ⟨hm, hp⟩ := never_another_file path es e hl
    rcases hp with hp | hp
    · exact absurd hp (h e hm).1
    · rw [(h e hm).2] at hp
      cases hp

/-! ### Refreshes before the render

The aim is kept apart from the line a refresh remembers. -/

inductive Event where
  /-- `SPC g d` on a file -/
  | aim (path : String)
  /-- another run of `tuned-git-status`, with point on `under` -/
  | refresh (under : Option String)
  | render

structure View where
  aim : Option String
  saved : Option String
  point : Option String
deriving DecidableEq, Repr

def step (s : View) : Event → View
  | .aim p => { s with aim := some p }
  | .refresh under => { s with saved := under }
  | .render => ⟨none, none, s.aim.or s.saved⟩

def run (s : View) (es : List Event) : View := es.foldl step s

/-- **Whatever refreshes come first, the render goes to the file.** -/
theorem the_aim_survives_refreshes (s : View) (p : String) (unders : List (Option String)) :
    (run s (.aim p :: unders.map .refresh ++ [.render])).point = some p := by
  have keep : ∀ (l : List (Option String)) (t : View), t.aim = some p →
      (run t (l.map .refresh)).aim = some p := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons u l ih => exact fun t h => ih (step t (.refresh u)) h
  have h := keep unders (step s (.aim p)) rfl
  unfold run at h ⊢
  rw [List.cons_append, List.foldl_cons, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [step] at h ⊢
  rw [h]
  rfl

/-- Without an aim a render goes back to the remembered line, as before. -/
theorem without_an_aim_point_is_restored (s : View) (h : s.aim = none) (u : Option String) :
    (run s [.refresh u, .render]).point = u := by
  simp [run, step, h]

/-! ## The signs -/

/-- Two signs belong to one change: adjacent lines and neither a deletion. -/
def glued (p s : Nat × Kind) : Bool :=
  p.1 + 1 == s.1 && p.2 != .delete && s.2 != .delete

/-- The lines `next-hunk` stops at; `last` is the sign before. -/
def stops : Option (Nat × Kind) → List (Nat × Kind) → List Nat
  | _, [] => []
  | last, s :: ss =>
    if last.any (glued · s) then stops (some s) ss else s.1 :: stops (some s) ss

/-- The line `next-hunk` goes to from `point`. -/
def next (point : Nat) (ss : List (Nat × Kind)) : Option Nat :=
  (stops none ss).find? (fun l => point < l)

theorem stops_sub (last : Option (Nat × Kind)) (ss : List (Nat × Kind)) :
    ∀ l ∈ stops last ss, l ∈ ss.map (·.1) := by
  induction ss generalizing last with
  | nil => simp [stops]
  | cons x xs ih =>
    intro l hl
    simp only [stops] at hl
    split at hl
    · exact List.mem_cons_of_mem _ (ih _ l hl)
    · rcases List.mem_cons.mp hl with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ l h)

theorem next_moves_down_onto_a_sign (point l : Nat) (ss : List (Nat × Kind))
    (h : next point ss = some l) : point < l ∧ l ∈ ss.map (·.1) := by
  unfold next at h
  have hp := List.find?_some h
  simp at hp
  exact ⟨hp, stops_sub _ _ _ (List.mem_of_find?_eq_some h)⟩

/-- At least one unchanged new line lies between one hunk and the next. -/
def Apart : List Hunk → Prop
  | g :: h :: t => g.newStart + g.newLen < h.newStart ∧ Apart (h :: t)
  | _ => True

theorem walk_apart {α : Type} (ops : List (Op α)) (i j : Nat) (cur : Option Hunk)
    (hc : ∀ h, cur = some h → h.newStart + h.newLen = j) :
    Apart (walk ops i j cur) ∧
    ∀ g, (walk ops i j cur).head? = some g →
      match cur with
      | some h => g.newStart = h.newStart
      | none => j ≤ g.newStart := by
  induction ops generalizing i j cur with
  | nil => cases cur <;> simp [walk, Apart]
  | cons o ops ih =>
    cases o with
    | keep x =>
      have r := ih (i + 1) (j + 1) none (by simp)
      cases cur with
      | none =>
        simp only [walk, Option.toList_none, List.nil_append]
        refine ⟨r.1, fun g hg => ?_⟩
        have h2 := r.2 g hg
        simp only at h2 ⊢
        omega
      | some h =>
        have hj := hc h rfl
        simp only [walk, Option.toList_some, List.cons_append, List.nil_append]
        constructor
        · cases hw : walk ops (i + 1) (j + 1) none with
          | nil => trivial
          | cons g gs =>
            have h2 := r.2 g (by rw [hw]; rfl)
            rw [hw] at r
            simp only at h2
            exact ⟨by omega, r.1⟩
        · intro g hg
          simp at hg
          simp [hg]
    | del x =>
      simp only [walk]
      cases cur with
      | none =>
        have r := ih (i + 1) j (some ⟨i, 1, j, 0⟩) (by intro h e; cases e; simp)
        exact ⟨r.1, fun g hg => by have h2 := r.2 g hg; simp only at h2 ⊢; omega⟩
      | some c =>
        have r := ih (i + 1) j (some { c with oldLen := c.oldLen + 1 })
          (by intro h e; cases e; exact hc c rfl)
        exact ⟨r.1, r.2⟩
    | ins y =>
      simp only [walk]
      cases cur with
      | none =>
        have r := ih i (j + 1) (some ⟨i, 0, j, 1⟩) (by intro h e; cases e; simp)
        exact ⟨r.1, fun g hg => by have h2 := r.2 g hg; simp only at h2 ⊢; omega⟩
      | some c =>
        have r := ih i (j + 1) (some { c with newLen := c.newLen + 1 })
          (by intro h e; cases e; have := hc c rfl; simp; omega)
        exact ⟨r.1, r.2⟩

/-- The line of a hunk's first sign, in a buffer of `n` lines. -/
def firstLine (n : Nat) (h : Hunk) : Nat :=
  if h.newLen = 0 then min h.newStart (n - 1) else h.newStart

theorem stops_run (k : Kind) (hk : k ≠ .delete) (s m : Nat) (rest : List (Nat × Kind)) :
    stops (some (s, k)) ((List.range' (s + 1) m).map (·, k) ++ rest) =
      stops (some (s + m, k)) rest := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have g : glued (s, k) (s + 1, k) = true := by simp [glued, hk]
    simp only [List.range'_succ, List.map_cons, List.cons_append, stops, Option.any_some, g,
      ite_true]
    rw [ih (s + 1)]
    congr 2
    simp
    omega

/-- Nothing before these hunks is glued to their first sign. -/
def Free (last : Option (Nat × Kind)) (hs : List Hunk) : Prop :=
  ∀ p h, last = some p → hs.head? = some h → p.2 = .delete ∨ p.1 + 1 < h.newStart

theorem stops_hunks (n : Nat) (hs : List Hunk) (last : Option (Nat × Kind))
    (apart : Apart hs) (free : Free last hs) :
    stops last (hs.flatMap (signsOf n)) = hs.map (firstLine n) := by
  induction hs generalizing last with
  | nil => simp [stops]
  | cons h hs ih =>
    have tail : Apart hs := by
      cases hs with
      | nil => trivial
      | cons g gs => exact apart.2
    have notGlued : ∀ s : Nat × Kind, (s.2 = .delete ∨ s.1 = h.newStart) →
        last.any (glued · s) = false := by
      intro s hs'
      cases hl : last with
      | none => rfl
      | some p =>
        simp only [Option.any_some, glued]
        rcases hs' with hd | he
        · simp [hd]
        · rcases free p h hl rfl with hp | hp
          · simp [hp]
          · have : (p.1 + 1 == s.1) = false := by
              simp
              omega
            simp [this]
    rw [List.flatMap_cons, List.map_cons]
    by_cases hz : h.newLen = 0
    · have e : signsOf n h = [(min h.newStart (n - 1), .delete)] := by simp [signsOf, hz]
      rw [e, List.cons_append, List.nil_append]
      simp only [stops, notGlued (min h.newStart (n - 1), Kind.delete) (Or.inl rfl),
        Bool.false_eq_true, ite_false]
      rw [ih _ tail (fun p _ hp _ => by cases hp; exact .inl rfl)]
      simp [firstLine, hz]
    · obtain ⟨m, hm⟩ : ∃ m, h.newLen = m + 1 := ⟨h.newLen - 1, by omega⟩
      obtain ⟨k, hk, e⟩ : ∃ k : Kind, k ≠ .delete ∧
          signsOf n h = (List.range' h.newStart (m + 1)).map (·, k) := by
        refine ⟨if h.oldLen = 0 then .add else .change, by split <;> simp, ?_⟩
        simp [signsOf, hm, List.range'_eq_map_range, Function.comp_def]
      rw [e, List.range'_succ, List.map_cons, List.cons_append]
      simp only [stops, notGlued (h.newStart, k) (Or.inr rfl), Bool.false_eq_true, ite_false]
      rw [stops_run k hk, ih _ tail]
      · simp [firstLine, hm]
      · intro p g hp hg
        cases hp
        cases hs with
        | nil => cases hg
        | cons g' gs =>
          cases hg
          have := apart.1
          exact .inr (by simp only; omega)

/-- **Every change has a stop**: the stops are the first sign of each hunk, one
each. -/
theorem every_change_has_a_stop {α : Type} [DecidableEq α] (ops : List (Op α)) :
    stops none (signs ops) = (hunks ops).map (firstLine (target ops).length) := by
  apply stops_hunks
  · exact (walk_apart ops 0 0 none (by simp)).1
  · intro p _ hp
    cases hp

end Tuned.GitLanding
