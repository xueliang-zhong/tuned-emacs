/-
# `tuned-git-gutter.el`: a line diff in the editor, and when it may be shown

The gutter diffs the buffer against the index blob itself, in Emacs, so that
an edit costs no process.  Lines carry their newline; a last line without one
is another line, as git sees it.

`tuned-git-gutter--script` is Myers' greedy search.  The model keeps what the
Lisp keeps: for every diagonal the one path that reaches furthest, each path
with the script that got it there.  On equal reach the insertion wins.  Past
`cap` changed lines the search gives up and the whole text is one change.

What is proved, for every pair of texts and every cap:

* the script turns the old text into the new one (`diff_sound`);
* no script is cheaper than `dist`, and within the cap the search returns one
  that costs exactly `dist` (`diff_minimal`): dropping all but the furthest
  path of a diagonal loses nothing;
* cutting the common head and tail off first keeps both (`trimmed_sound`,
  `trimmed_minimal`);
* the hunks rebuild the new text from the old one (`patch_hunks`), every
  sign is on a line of the buffer (`sign_in_range`), and nothing is drawn
  exactly when the texts are equal (`signs_nil_iff`).

The second half is the asynchronous part: the index blob arrives later than it
was asked for.
-/

namespace Tuned.GitGutter

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-! ## Scripts -/

inductive Op (α : Type) where
  | keep (x : α)
  | del (x : α)
  | ins (y : α)

def source : List (Op α) → List α
  | [] => []
  | .keep x :: ops => x :: source ops
  | .del x :: ops => x :: source ops
  | .ins _ :: ops => source ops

def target : List (Op α) → List α
  | [] => []
  | .keep x :: ops => x :: target ops
  | .del _ :: ops => target ops
  | .ins y :: ops => y :: target ops

def cost : List (Op α) → Nat
  | [] => 0
  | .keep _ :: ops => cost ops
  | .del _ :: ops => cost ops + 1
  | .ins _ :: ops => cost ops + 1

theorem source_append (p q : List (Op α)) : source (p ++ q) = source p ++ source q := by
  induction p with
  | nil => rfl
  | cons o p ih => cases o <;> simp [source, ih]

theorem target_append (p q : List (Op α)) : target (p ++ q) = target p ++ target q := by
  induction p with
  | nil => rfl
  | cons o p ih => cases o <;> simp [target, ih]

theorem cost_append (p q : List (Op α)) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons o p ih => cases o <;> simp [cost, ih] <;> omega

/-! ## The distance -/

def lcs : List α → List α → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: a, y :: b =>
    if x = y then lcs a b + 1 else max (lcs (x :: a) b) (lcs a (y :: b))
termination_by a b => a.length + b.length

/-- Lines deleted plus lines inserted by a cheapest script. -/
def dist (a b : List α) : Nat := a.length + b.length - 2 * lcs a b

theorem lcs_nil_left (b : List α) : lcs [] b = 0 := by simp [lcs]

theorem lcs_nil_right (a : List α) : lcs a [] = 0 := by cases a <;> simp [lcs]

theorem lcs_cons (x y : α) (a b : List α) :
    lcs (x :: a) (y :: b) =
      if x = y then lcs a b + 1 else max (lcs (x :: a) b) (lcs a (y :: b)) := by
  simp [lcs]

theorem lcs_le_left (a b : List α) : lcs a b ≤ a.length := by
  fun_induction lcs a b <;> (try simp only [List.length_cons, List.length_nil] at *) <;>
    first | omega | exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem lcs_le_right (a b : List α) : lcs a b ≤ b.length := by
  fun_induction lcs a b <;> (try simp only [List.length_cons, List.length_nil] at *) <;>
    first | omega | exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- One more line adds at most one to the common part, and never takes any
away. -/
theorem lcs_step (n : Nat) : ∀ a b : List α, a.length + b.length = n → ∀ z : α,
    lcs a b ≤ lcs (z :: a) b ∧ lcs (z :: a) b ≤ lcs a b + 1 ∧
    lcs a b ≤ lcs a (z :: b) ∧ lcs a (z :: b) ≤ lcs a b + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn z
    have left : lcs a b ≤ lcs (z :: a) b ∧ lcs (z :: a) b ≤ lcs a b + 1 := by
      cases b with
      | nil => simp [lcs_nil_right]
      | cons y b =>
        have hb := ih (a.length + b.length) (by simp at hn; omega) a b rfl y
        have hz := ih (a.length + b.length) (by simp at hn; omega) a b rfl z
        rw [lcs_cons]
        try (split <;> omega)
    have right : lcs a b ≤ lcs a (z :: b) ∧ lcs a (z :: b) ≤ lcs a b + 1 := by
      cases a with
      | nil => simp [lcs_nil_left]
      | cons x a =>
        have ha := ih (a.length + b.length) (by simp at hn; omega) a b rfl x
        have hz := ih (a.length + b.length) (by simp at hn; omega) a b rfl z
        rw [lcs_cons]
        try (split <;> omega)
    exact ⟨left.1, left.2, right.1, right.2⟩

theorem lcs_consL (z : α) (a b : List α) :
    lcs a b ≤ lcs (z :: a) b ∧ lcs (z :: a) b ≤ lcs a b + 1 :=
  have h := lcs_step _ a b rfl z
  ⟨h.1, h.2.1⟩

theorem lcs_consR (z : α) (a b : List α) :
    lcs a b ≤ lcs a (z :: b) ∧ lcs a (z :: b) ≤ lcs a b + 1 :=
  have h := lcs_step _ a b rfl z
  ⟨h.2.2.1, h.2.2.2⟩

theorem lcs_diag (x y : α) (a b : List α) : lcs (x :: a) (y :: b) ≤ lcs a b + 1 := by
  rw [lcs_cons]
  have h1 := lcs_consL x a b
  have h2 := lcs_consR y a b
  split <;> omega

theorem dist_keep (x : α) (a b : List α) : dist (x :: a) (x :: b) = dist a b := by
  have h1 := lcs_le_left a b
  have h2 := lcs_le_right a b
  simp [dist, lcs_cons]
  omega

/-- Moving down a diagonal never makes the rest harder. -/
theorem dist_drop (j : Nat) (a b : List α) (ha : j ≤ a.length) (hb : j ≤ b.length) :
    dist (a.drop j) (b.drop j) ≤ dist a b := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        have step : dist a b ≤ dist (x :: a) (y :: b) := by
          have h := lcs_diag x y a b
          have h1 := lcs_le_left a b
          have h2 := lcs_le_right a b
          simp [dist]
          omega
        have := ih a b (by simp at ha; omega) (by simp at hb; omega)
        simp only [List.drop_succ_cons]
        omega

/-- **No script is cheaper than `dist`.** -/
theorem dist_le_cost (ops : List (Op α)) (ra rb : List α) :
    dist (source ops ++ ra) (target ops ++ rb) ≤ cost ops + dist ra rb := by
  induction ops with
  | nil => simp [source, target, cost]
  | cons o ops ih =>
    cases o with
    | keep x => simpa [source, target, cost, dist_keep] using ih
    | del x =>
      have h := lcs_consL x (source ops ++ ra) (target ops ++ rb)
      have h1 := lcs_le_left (source ops ++ ra) (target ops ++ rb)
      have h2 := lcs_le_right (source ops ++ ra) (target ops ++ rb)
      simp only [source, target, cost, List.cons_append]
      simp only [dist, List.length_cons] at ih ⊢
      omega
    | ins y =>
      have h := lcs_consR y (source ops ++ ra) (target ops ++ rb)
      have h1 := lcs_le_left (source ops ++ ra) (target ops ++ rb)
      have h2 := lcs_le_right (source ops ++ ra) (target ops ++ rb)
      simp only [source, target, cost, List.cons_append]
      simp only [dist, List.length_cons] at ih ⊢
      omega

/-! ## The search -/

/-- A path: what is left of both texts, and the script so far, last first. -/
structure Path (α : Type) where
  ra : List α
  rb : List α
  ops : List (Op α)

/-- The diagonal, counted from the far end. -/
def diag (p : Path α) : Int := (p.ra.length : Int) - p.rb.length

def snake : List α → List α → List (Op α) → Path α
  | x :: a, y :: b, ops =>
    if x = y then snake a b (.keep x :: ops) else ⟨x :: a, y :: b, ops⟩
  | a, b, ops => ⟨a, b, ops⟩

def insChild (p : Path α) : Option (Path α) :=
  match p.rb with
  | y :: rb => some (snake p.ra rb (.ins y :: p.ops))
  | [] => none

def delChild (p : Path α) : Option (Path α) :=
  match p.ra with
  | x :: ra => some (snake ra p.rb (.del x :: p.ops))
  | [] => none

/-- Keep, on each diagonal, the path with the least left to do.  The one
already there wins a tie. -/
def put (s : Path α) : List (Path α) → List (Path α)
  | [] => [s]
  | t :: f =>
    if diag t = diag s then
      (if s.ra.length < t.ra.length then s else t) :: f
    else t :: put s f

def step (f : List (Path α)) : List (Path α) :=
  (f.filterMap insChild ++ f.filterMap delChild).foldl (fun acc s => put s acc) []

def finished (p : Path α) : Bool := p.ra.isEmpty && p.rb.isEmpty

def search : Nat → List (Path α) → Option (List (Op α))
  | fuel, f =>
    match f.find? finished with
    | some s => some s.ops.reverse
    | none =>
      match fuel with
      | 0 => none
      | n + 1 => search n (step f)

def diff (cap : Nat) (a b : List α) : List (Op α) :=
  (search cap [snake a b []]).getD (a.map .del ++ b.map .ins)

/-! ### Soundness -/

/-- The path's script and what it has left make up the two texts. -/
def Good (a b : List α) (p : Path α) : Prop :=
  source p.ops.reverse ++ p.ra = a ∧ target p.ops.reverse ++ p.rb = b

theorem snake_good (a b : List α) (ra rb : List α) (ops : List (Op α))
    (h : Good a b ⟨ra, rb, ops⟩) : Good a b (snake ra rb ops) := by
  fun_induction snake ra rb ops with
  | case1 a' y b' ops ih =>
    apply ih
    simpa [Good, source_append, target_append, source, target] using h
  | case2 => exact h
  | case3 => exact h

theorem snake_cost (ra rb : List α) (ops : List (Op α)) :
    cost (snake ra rb ops).ops = cost ops := by
  fun_induction snake ra rb ops <;> simp_all [cost]

theorem snake_dist (ra rb : List α) (ops : List (Op α)) :
    dist (snake ra rb ops).ra (snake ra rb ops).rb = dist ra rb := by
  fun_induction snake ra rb ops <;> simp_all [dist_keep]

/-- A snake stops at different heads or at the end of one text. -/
def Stopped (p : Path α) : Prop :=
  ∀ x y a b, p.ra = x :: a → p.rb = y :: b → x ≠ y

theorem snake_stopped (ra rb : List α) (ops : List (Op α)) :
    Stopped (snake ra rb ops) := by
  fun_induction snake ra rb ops with
  | case1 a y b ops ih => exact ih
  | case2 x a y b ops h =>
    intro x' y' a' b' h1 h2
    simp only [List.cons.injEq] at h1 h2
    rw [← h1.1, ← h2.1]; exact h
  | case3 a b ops h =>
    intro x' y' a' b' h1 h2
    exact absurd (h x' a' y' b' h1 h2) (by simp)

/-- Everything a path of `d` changes must satisfy. -/
def Inv (a b : List α) (d : Nat) (p : Path α) : Prop :=
  Good a b p ∧ cost p.ops = d ∧ Stopped p

theorem insChild_inv (a b : List α) (d : Nat) (p c : Path α)
    (h : Inv a b d p) (hc : insChild p = some c) : Inv a b (d + 1) c := by
  obtain ⟨hg, hd, _⟩ := h
  unfold insChild at hc
  split at hc
  · rename_i y rb hrb
    cases hc
    refine ⟨snake_good _ _ _ _ _ ?_, ?_, snake_stopped _ _ _⟩
    · simpa [Good, source_append, target_append, source, target, hrb] using hg
    · simp [snake_cost, cost, hd]
  · cases hc

theorem delChild_inv (a b : List α) (d : Nat) (p c : Path α)
    (h : Inv a b d p) (hc : delChild p = some c) : Inv a b (d + 1) c := by
  obtain ⟨hg, hd, _⟩ := h
  unfold delChild at hc
  split at hc
  · rename_i x ra hra
    cases hc
    refine ⟨snake_good _ _ _ _ _ ?_, ?_, snake_stopped _ _ _⟩
    · simpa [Good, source_append, target_append, source, target, hra] using hg
    · simp [snake_cost, cost, hd]
  · cases hc

theorem mem_put (s q : Path α) (f : List (Path α)) (h : q ∈ put s f) :
    q = s ∨ q ∈ f := by
  induction f with
  | nil => simp [put] at h; exact .inl h
  | cons t f ih =>
    simp only [put] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · split at h
        · exact .inl h
        · exact .inr (h ▸ List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self ..)
      · rcases ih h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_foldl_put (l acc : List (Path α)) (q : Path α)
    (h : q ∈ l.foldl (fun acc s => put s acc) acc) : q ∈ l ∨ q ∈ acc := by
  induction l generalizing acc with
  | nil => exact .inr h
  | cons s l ih =>
    rcases ih (put s acc) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases mem_put s q acc h with h | h
      · exact .inl (h ▸ List.mem_cons_self ..)
      · exact .inr h

theorem step_inv (a b : List α) (d : Nat) (f : List (Path α))
    (h : ∀ p ∈ f, Inv a b d p) : ∀ q ∈ step f, Inv a b (d + 1) q := by
  intro q hq
  unfold step at hq
  rcases mem_foldl_put _ _ _ hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨p, hp, hc⟩ := List.mem_filterMap.mp hq
      exact insChild_inv a b d p q (h p hp) hc
    · obtain ⟨p, hp, hc⟩ := List.mem_filterMap.mp hq
      exact delChild_inv a b d p q (h p hp) hc
  · simp at hq

theorem search_good (a b : List α) (fuel d : Nat) (f : List (Path α))
    (h : ∀ p ∈ f, Inv a b d p) (ops : List (Op α)) (hs : search fuel f = some ops) :
    source ops = a ∧ target ops = b := by
  induction fuel generalizing d f with
  | zero =>
    unfold search at hs
    split at hs
    · rename_i s hfind
      cases hs
      have hmem := List.mem_of_find?_eq_some hfind
      have hfin := List.find?_some hfind
      simp [finished] at hfin
      have := (h s hmem).1
      simpa [Good, hfin.1, hfin.2] using this
    · cases hs
  | succ n ih =>
    unfold search at hs
    split at hs
    · rename_i s hfind
      cases hs
      have hmem := List.mem_of_find?_eq_some hfind
      have hfin := List.find?_some hfind
      simp [finished] at hfin
      have := (h s hmem).1
      simpa [Good, hfin.1, hfin.2] using this
    · exact ih (d + 1) (step f) (step_inv a b d f h) hs

theorem start_inv (a b : List α) : ∀ p ∈ [snake a b []], Inv a b 0 p := by
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  refine ⟨snake_good _ _ _ _ _ ?_, ?_, snake_stopped _ _ _⟩
  · simp [Good, source, target]
  · simp [snake_cost, cost]

theorem source_replace (a b : List α) : source (a.map .del ++ b.map .ins) = a := by
  have h1 : source (a.map (Op.del (α := α))) = a := by
    induction a <;> simp_all [source]
  have h2 : source (b.map (Op.ins (α := α))) = [] := by
    induction b <;> simp_all [source]
  simp [source_append, h1, h2]

theorem target_replace (a b : List α) : target (a.map .del ++ b.map .ins) = b := by
  have h1 : target (a.map (Op.del (α := α))) = [] := by
    induction a <;> simp_all [target]
  have h2 : target (b.map (Op.ins (α := α))) = b := by
    induction b <;> simp_all [target]
  simp [target_append, h1, h2]

/-- **The script turns the old text into the new one**, whatever the cap. -/
theorem diff_sound (cap : Nat) (a b : List α) :
    source (diff cap a b) = a ∧ target (diff cap a b) = b := by
  unfold diff
  cases h : search cap [snake a b []] with
  | none => exact ⟨source_replace a b, target_replace a b⟩
  | some ops => exact search_good a b cap 0 _ (start_inv a b) ops h

/-! ### Minimality -/

theorem put_covers (s : Path α) (f : List (Path α)) :
    (∃ t ∈ put s f, diag t = diag s ∧ t.ra.length ≤ s.ra.length) ∧
    (∀ u ∈ f, ∃ t ∈ put s f, diag t = diag u ∧ t.ra.length ≤ u.ra.length) := by
  induction f with
  | nil => simp [put]
  | cons v f ih =>
    by_cases hd : diag v = diag s
    · by_cases hl : s.ra.length < v.ra.length
      · have hp : put s (v :: f) = s :: f := by simp [put, hd, hl]
        rw [hp]
        refine ⟨⟨s, List.mem_cons_self .., rfl, Nat.le_refl _⟩, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · exact ⟨s, List.mem_cons_self .., by rw [hu, hd], by rw [hu]; omega⟩
        · exact ⟨u, List.mem_cons_of_mem _ hu, rfl, Nat.le_refl _⟩
      · have hp : put s (v :: f) = v :: f := by simp [put, hd, hl]
        rw [hp]
        refine ⟨⟨v, List.mem_cons_self .., hd, by omega⟩, ?_⟩
        intro u hu
        exact ⟨u, hu, rfl, Nat.le_refl _⟩
    · have hp : put s (v :: f) = v :: put s f := by simp [put, hd]
      rw [hp]
      obtain ⟨⟨t, ht, h1, h2⟩, hrest⟩ := ih
      refine ⟨⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with hu | hu
      · exact ⟨v, List.mem_cons_self .., by rw [hu], by rw [hu]; omega⟩
      · obtain ⟨t', ht', h1', h2'⟩ := hrest u hu
        exact ⟨t', List.mem_cons_of_mem _ ht', h1', h2'⟩

theorem foldl_put_covers (l acc : List (Path α)) (u : Path α) (hu : u ∈ l ∨ u ∈ acc) :
    ∃ t ∈ l.foldl (fun acc s => put s acc) acc,
      diag t = diag u ∧ t.ra.length ≤ u.ra.length := by
  induction l generalizing acc u with
  | nil =>
    rcases hu with hu | hu
    · simp at hu
    · exact ⟨u, hu, rfl, Nat.le_refl _⟩
  | cons s l ih =>
    have through : ∀ v ∈ put s acc, diag v = diag u → v.ra.length ≤ u.ra.length →
        ∃ t ∈ (s :: l).foldl (fun acc s => put s acc) acc,
          diag t = diag u ∧ t.ra.length ≤ u.ra.length := by
      intro v hv h1 h2
      obtain ⟨t, ht, h3, h4⟩ := ih (put s acc) v (.inr hv)
      exact ⟨t, ht, by rw [h3, h1], by omega⟩
    rcases hu with hu | hu
    · rcases List.mem_cons.mp hu with hu | hu
      · obtain ⟨v, hv, h1, h2⟩ := (put_covers s acc).1
        exact through v hv (by rw [h1, hu]) (by rw [hu]; exact h2)
      · exact ih (put s acc) u (.inl hu)
    · obtain ⟨v, hv, h1, h2⟩ := (put_covers s acc).2 u hu
      exact through v hv h1 h2

/-- A path that reaches further on the same diagonal is no worse off. -/
theorem further_is_no_worse (a b : List α) (t c : Path α)
    (ht : Good a b t) (hc : Good a b c)
    (hd : diag t = diag c) (hl : t.ra.length ≤ c.ra.length) :
    dist t.ra t.rb ≤ dist c.ra c.rb := by
  have hta : t.ra <:+ a := ⟨_, ht.1⟩
  have hca : c.ra <:+ a := ⟨_, hc.1⟩
  have htb : t.rb <:+ b := ⟨_, ht.2⟩
  have hcb : c.rb <:+ b := ⟨_, hc.2⟩
  have hlb : t.rb.length ≤ c.rb.length := by simp only [diag] at hd; omega
  have sa := List.suffix_of_suffix_length_le hta hca hl
  have sb := List.suffix_of_suffix_length_le htb hcb hlb
  have ea := List.suffix_iff_eq_drop.mp sa
  have eb := List.suffix_iff_eq_drop.mp sb
  have hj : c.rb.length - t.rb.length = c.ra.length - t.ra.length := by
    simp only [diag] at hd; omega
  rw [hj] at eb
  rw [ea, eb]
  simp only [diag] at hd
  exact dist_drop _ _ _ (by omega) (by omega)

/-- From a stopped path that is not at the end, one child is one change
nearer. -/
theorem a_child_is_nearer (p : Path α) (hs : Stopped p) (hpos : 0 < dist p.ra p.rb) :
    ∃ c, (insChild p = some c ∨ delChild p = some c) ∧
      dist c.ra c.rb + 1 = dist p.ra p.rb := by
  obtain ⟨ra, rb, ops⟩ := p
  cases ra with
  | nil =>
    cases rb with
    | nil => simp [dist, lcs_nil_left] at hpos
    | cons y rb =>
      refine ⟨_, .inl rfl, ?_⟩
      simp [snake_dist]
      simp [dist, lcs_nil_left]
  | cons x ra =>
    cases rb with
    | nil =>
      refine ⟨_, .inr rfl, ?_⟩
      simp [snake_dist]
      simp [dist, lcs_nil_right]
    | cons y rb =>
      have hne : x ≠ y := hs x y ra rb rfl rfl
      have e := lcs_cons x y ra rb
      rw [ite_eq_right hne] at e
      have h1 := lcs_le_left (x :: ra) rb
      have h2 := lcs_le_right (x :: ra) rb
      have h3 := lcs_le_left ra (y :: rb)
      have h4 := lcs_le_right ra (y :: rb)
      by_cases hm : lcs ra (y :: rb) ≤ lcs (x :: ra) rb
      · refine ⟨_, .inl rfl, ?_⟩
        simp only [snake_dist]
        simp only [dist, List.length_cons] at *
        omega
      · refine ⟨_, .inr rfl, ?_⟩
        simp only [snake_dist]
        simp only [dist, List.length_cons] at *
        omega

/-- A path on the way of a cheapest script. -/
def OnBest (a b : List α) (d : Nat) (p : Path α) : Prop :=
  d + dist p.ra p.rb = dist a b

theorem lower_bound (a b : List α) (d : Nat) (p : Path α) (h : Inv a b d p) :
    dist a b ≤ d + dist p.ra p.rb := by
  have := dist_le_cost p.ops.reverse p.ra p.rb
  rw [h.1.1, h.1.2] at this
  have hc : cost p.ops.reverse = cost p.ops := by
    induction p.ops with
    | nil => rfl
    | cons o l ih => cases o <;> simp [cost_append, cost, ih]
  rw [hc, h.2.1] at this
  exact this

theorem step_keeps_best (a b : List α) (d : Nat) (f : List (Path α))
    (h : ∀ p ∈ f, Inv a b d p) (p : Path α) (hp : p ∈ f)
    (hbest : OnBest a b d p) (hpos : 0 < dist p.ra p.rb) :
    ∃ q ∈ step f, OnBest a b (d + 1) q := by
  obtain ⟨c, hc, hdist⟩ := a_child_is_nearer p (h p hp).2.2 hpos
  have hcinv : Inv a b (d + 1) c := by
    rcases hc with hc | hc
    · exact insChild_inv a b d p c (h p hp) hc
    · exact delChild_inv a b d p c (h p hp) hc
  have hmem : c ∈ f.filterMap insChild ++ f.filterMap delChild := by
    rcases hc with hc | hc
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨p, hp, hc⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hc⟩)
  obtain ⟨t, ht, h1, h2⟩ := foldl_put_covers _ [] c (.inl hmem)
  have htinv := step_inv a b d f h t ht
  have hle := further_is_no_worse a b t c htinv.1 hcinv.1 h1 h2
  have hlow := lower_bound a b (d + 1) t htinv
  refine ⟨t, ht, ?_⟩
  unfold OnBest at *
  omega

theorem search_best (a b : List α) (fuel d : Nat) (f : List (Path α))
    (h : ∀ p ∈ f, Inv a b d p) (hbest : ∃ p ∈ f, OnBest a b d p)
    (hfuel : dist a b ≤ d + fuel) :
    ∃ ops, search fuel f = some ops ∧ cost ops = dist a b := by
  have done : ∀ s, f.find? finished = some s →
      cost s.ops.reverse = dist a b := by
    intro s hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hfin := List.find?_some hfind
    simp [finished] at hfin
    have hlow := dist_le_cost s.ops.reverse s.ra s.rb
    have hg := (h s hmem).1
    rw [hg.1, hg.2] at hlow
    have z : dist s.ra s.rb = 0 := by simp [hfin.1, hfin.2, dist, lcs_nil_left]
    have hc : cost s.ops.reverse = cost s.ops := by
      induction s.ops with
      | nil => rfl
      | cons o l ih => cases o <;> simp [cost_append, cost, ih]
    obtain ⟨p, hp, hb⟩ := hbest
    unfold OnBest at hb
    have := (h s hmem).2.1
    have := (h p hp).2.1
    omega
  induction fuel generalizing d f with
  | zero =>
    obtain ⟨p, hp, hb⟩ := hbest
    have hz : dist p.ra p.rb = 0 := by unfold OnBest at hb; omega
    have hfin : finished p = true := by
      have hs := (h p hp).2.2
      obtain ⟨ra, rb, ops⟩ := p
      cases ra with
      | nil =>
        cases rb with
        | nil => rfl
        | cons y rb => simp [dist, lcs_nil_left] at hz
      | cons x ra =>
        cases rb with
        | nil => simp [dist, lcs_nil_right] at hz
        | cons y rb =>
          obtain ⟨c, _, hc⟩ : ∃ c : Nat, True ∧ c = 0 := ⟨0, trivial, rfl⟩
          have hne : x ≠ y := hs x y ra rb rfl rfl
          have e := lcs_cons x y ra rb
          rw [ite_eq_right hne] at e
          have h1 := lcs_le_left (x :: ra) rb
          have h2 := lcs_le_right (x :: ra) rb
          have h3 := lcs_le_left ra (y :: rb)
          have h4 := lcs_le_right ra (y :: rb)
          simp only [dist, List.length_cons] at *
          omega
    cases hfind : f.find? finished with
    | none => exact absurd hfin (by simpa using List.find?_eq_none.mp hfind p hp)
    | some s =>
      exact ⟨s.ops.reverse, by simp [search, hfind], done s hfind⟩
  | succ n ih =>
    cases hfind : f.find? finished with
    | some s => exact ⟨s.ops.reverse, by simp [search, hfind], done s hfind⟩
    | none =>
      obtain ⟨p, hp, hb⟩ := hbest
      have hpos : 0 < dist p.ra p.rb := by
        refine Nat.pos_of_ne_zero fun hz => ?_
        have hs := (h p hp).2.2
        have hn := List.find?_eq_none.mp hfind p hp
        apply hn
        obtain ⟨ra, rb, ops⟩ := p
        cases ra with
        | nil =>
          cases rb with
          | nil => rfl
          | cons y rb => simp [dist, lcs_nil_left] at hz
        | cons x ra =>
          cases rb with
          | nil => simp [dist, lcs_nil_right] at hz
          | cons y rb =>
            have hne : x ≠ y := hs x y ra rb rfl rfl
            have e := lcs_cons x y ra rb
            rw [ite_eq_right hne] at e
            have h1 := lcs_le_left (x :: ra) rb
            have h2 := lcs_le_right (x :: ra) rb
            have h3 := lcs_le_left ra (y :: rb)
            have h4 := lcs_le_right ra (y :: rb)
            simp only [dist, List.length_cons] at *
            omega
      obtain ⟨q, hq, hqb⟩ := step_keeps_best a b d f h p hp hb hpos
      have hsearch : search (n + 1) f = search n (step f) := by simp [search, hfind]
      rw [hsearch]
      apply ih (d + 1) (step f) (step_inv a b d f h) ⟨q, hq, hqb⟩ (by omega)
      intro s hfs
      have hmem := List.mem_of_find?_eq_some hfs
      have hfin := List.find?_some hfs
      simp [finished] at hfin
      have hinv := step_inv a b d f h s hmem
      have hlow := dist_le_cost s.ops.reverse s.ra s.rb
      rw [hinv.1.1, hinv.1.2] at hlow
      have z : dist s.ra s.rb = 0 := by simp [hfin.1, hfin.2, dist, lcs_nil_left]
      have hc : cost s.ops.reverse = cost s.ops := by
        induction s.ops with
        | nil => rfl
        | cons o l ih => cases o <;> simp [cost_append, cost, ih]
      unfold OnBest at hqb
      have hql := (step_inv a b d f h q hq).2.1
      have := hinv.2.1
      omega

/-- **Within the cap the script is a cheapest one.** -/
theorem diff_minimal (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    cost (diff cap a b) = dist a b := by
  have hbest : ∃ p ∈ [snake a b []], OnBest a b 0 p :=
    ⟨_, List.mem_singleton_self _, by simp [OnBest, snake_dist]⟩
  obtain ⟨ops, hs, hc⟩ := search_best a b cap 0 _ (start_inv a b) hbest (by omega)
  simp [diff, hs, hc]

/-! ## Cutting the common head and tail -/

def commonPrefix : List α → List α → List α
  | x :: a, y :: b => if x = y then x :: commonPrefix a b else []
  | _, _ => []

theorem commonPrefix_split (a b : List α) :
    commonPrefix a b ++ a.drop (commonPrefix a b).length = a ∧
    commonPrefix a b ++ b.drop (commonPrefix a b).length = b := by
  fun_induction commonPrefix a b <;> simp_all

def commonSuffix (a b : List α) : List α := (commonPrefix a.reverse b.reverse).reverse

theorem commonSuffix_split (a b : List α) :
    a.take (a.length - (commonSuffix a b).length) ++ commonSuffix a b = a ∧
    b.take (b.length - (commonSuffix a b).length) ++ commonSuffix a b = b := by
  have h := commonPrefix_split a.reverse b.reverse
  have key : ∀ l s : List α, s ++ l.reverse.drop s.length = l.reverse →
      l.take (l.length - s.reverse.length) ++ s.reverse = l := by
    intro l s hs
    have := congrArg List.reverse hs
    simpa [List.reverse_drop] using this
  exact ⟨key a _ h.1, key b _ h.2⟩

def keeps (l : List α) : List (Op α) := l.map .keep

theorem keeps_texts (l : List α) :
    source (keeps l) = l ∧ target (keeps l) = l ∧ cost (keeps l) = 0 := by
  induction l <;> simp_all [keeps, source, target, cost]

/-- The script as the Lisp builds it: head, the diff of the middle, tail. -/
def trimmed (cap : Nat) (a b : List α) : List (Op α) :=
  let p := commonPrefix a b
  let a' := a.drop p.length
  let b' := b.drop p.length
  let s := commonSuffix a' b'
  keeps p ++ diff cap (a'.take (a'.length - s.length)) (b'.take (b'.length - s.length))
    ++ keeps s

theorem trimmed_sound (cap : Nat) (a b : List α) :
    source (trimmed cap a b) = a ∧ target (trimmed cap a b) = b := by
  have hp := commonPrefix_split a b
  have hs := commonSuffix_split (a.drop (commonPrefix a b).length)
    (b.drop (commonPrefix a b).length)
  simp only [trimmed, source_append, target_append, keeps_texts, diff_sound,
    List.append_assoc]
  constructor
  · rw [hs.1, hp.1]
  · rw [hs.2, hp.2]

theorem dist_prefix (p a b : List α) : dist (p ++ a) (p ++ b) = dist a b := by
  induction p with
  | nil => rfl
  | cons x p ih => simpa [dist_keep] using ih

theorem lcs_reverse_le (a b : List α) : lcs a b ≤ lcs a.reverse b.reverse := by
  have key : ∀ ops : List (Op α),
      dist (source ops).reverse (target ops).reverse ≤ cost ops := by
    intro ops
    have h := dist_le_cost ops.reverse [] []
    have rs : ∀ l : List (Op α), source l.reverse = (source l).reverse ∧
        target l.reverse = (target l).reverse ∧ cost l.reverse = cost l := by
      intro l
      induction l with
      | nil => simp [source, target, cost]
      | cons o l ih =>
        cases o <;> simp [source_append, target_append, cost_append, source, target,
          cost, ih]
    have z : dist ([] : List α) [] = 0 := by simp [dist, lcs_nil_left]
    simpa [rs, z] using h
  have h := key (diff (dist a b) a b)
  rw [(diff_sound _ a b).1, (diff_sound _ a b).2,
    diff_minimal _ a b (Nat.le_refl _)] at h
  have h1 := lcs_le_left a b
  have h2 := lcs_le_right a b
  have h3 := lcs_le_left a.reverse b.reverse
  have h4 := lcs_le_right a.reverse b.reverse
  simp only [dist, List.length_reverse] at *
  omega

theorem dist_reverse (a b : List α) : dist a.reverse b.reverse = dist a b := by
  have h1 := lcs_reverse_le a b
  have h2 := lcs_reverse_le a.reverse b.reverse
  simp only [List.reverse_reverse] at h2
  simp only [dist, List.length_reverse]
  omega

theorem dist_suffix (s a b : List α) : dist (a ++ s) (b ++ s) = dist a b := by
  rw [← dist_reverse (a ++ s), ← dist_reverse a]
  simp only [List.reverse_append]
  exact dist_prefix _ _ _

/-- **Trimming loses nothing**: within the cap the whole script is still a
cheapest one. -/
theorem trimmed_minimal (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    cost (trimmed cap a b) = dist a b := by
  have hp := commonPrefix_split a b
  have hs := commonSuffix_split (a.drop (commonPrefix a b).length)
    (b.drop (commonPrefix a b).length)
  have key : ∀ a' b' s : List α,
      a'.take (a'.length - s.length) ++ s = a' → b'.take (b'.length - s.length) ++ s = b' →
      dist a' b' = dist (a'.take (a'.length - s.length)) (b'.take (b'.length - s.length)) := by
    intro a' b' s h1 h2
    have := dist_suffix s (a'.take (a'.length - s.length)) (b'.take (b'.length - s.length))
    rwa [h1, h2] at this
  have pre := dist_prefix (commonPrefix a b) (a.drop (commonPrefix a b).length)
    (b.drop (commonPrefix a b).length)
  rw [hp.1, hp.2] at pre
  have e := pre.trans (key _ _ _ hs.1 hs.2)
  simp only [trimmed, cost_append, keeps_texts, Nat.zero_add, Nat.add_zero]
  rw [e]
  exact diff_minimal cap _ _ (e ▸ h)

/-! ## Hunks -/

structure Hunk where
  oldStart : Nat
  oldLen : Nat
  newStart : Nat
  newLen : Nat
deriving DecidableEq, Repr

/-- Runs of changes: `i` and `j` count the old and new lines passed, `cur` is
the open run. -/
def walk : List (Op α) → Nat → Nat → Option Hunk → List Hunk
  | [], _, _, cur => cur.toList
  | .keep _ :: ops, i, j, cur => cur.toList ++ walk ops (i + 1) (j + 1) none
  | .del _ :: ops, i, j, cur =>
    let h := cur.getD ⟨i, 0, j, 0⟩
    walk ops (i + 1) j (some { h with oldLen := h.oldLen + 1 })
  | .ins _ :: ops, i, j, cur =>
    let h := cur.getD ⟨i, 0, j, 0⟩
    walk ops i (j + 1) (some { h with newLen := h.newLen + 1 })

def hunks (ops : List (Op α)) : List Hunk := walk ops 0 0 none

/-- The new text, from the old one and the lines each hunk points at in the
new one. -/
def patch (a b : List α) : Nat → List Hunk → List α
  | i, [] => a.drop i
  | i, h :: hs =>
    (a.drop i).take (h.oldStart - i) ++ (b.drop h.newStart).take h.newLen ++
      patch a b (h.oldStart + h.oldLen) hs

/-- Where the walk is in both texts. -/
structure At (a b : List α) (ops : List (Op α)) (i j : Nat) : Prop where
  old : a.drop i = source ops
  new : b.drop j = target ops

theorem drop_next {l rest : List α} {i : Nat} {x : α} (h : l.drop i = x :: rest) :
    l.drop (i + 1) = rest := by
  rw [← List.drop_drop, h]
  rfl

/-- A run that is open at `(i, j)` and began at line `k` of the old text. -/
def Open (i j : Nat) (cur : Option Hunk) (k : Nat) : Prop :=
  match cur with
  | none => k = i
  | some h => h.oldStart = k ∧ h.oldStart + h.oldLen = i ∧ h.newStart + h.newLen = j

theorem patch_walk (a b : List α) (ops : List (Op α)) (i j k : Nat) (cur : Option Hunk)
    (hat : At a b ops i j) (ho : Open i j cur k) :
    patch a b k (walk ops i j cur) =
      (match cur with
        | none => target ops
        | some h => (b.drop h.newStart).take h.newLen ++ target ops) := by
  induction ops generalizing i j k cur with
  | nil =>
    cases cur with
    | none =>
      simp only [Open] at ho
      simp [walk, patch, ho, hat.old, source, target]
    | some h =>
      obtain ⟨h1, h2, _⟩ := ho
      subst h1
      simp [walk, patch, h2, hat.old, source, target]
  | cons o ops ih =>
    cases o with
    | keep x =>
      have hat' : At a b ops (i + 1) (j + 1) :=
        ⟨drop_next hat.old, drop_next hat.new⟩
      have later := ih (i + 1) (j + 1) (i + 1) none hat' rfl
      cases cur with
      | none =>
        simp only [Open] at ho
        subst ho
        simp only [walk, Option.toList_none, List.nil_append, target]
        have before : ∀ hs : List Hunk, (∀ h ∈ hs, k + 1 ≤ h.oldStart) →
            patch a b k hs = x :: patch a b (k + 1) hs := by
          intro hs hge
          have hk : a.drop k = x :: a.drop (k + 1) := by
            rw [hat'.old]; exact hat.old
          cases hs with
          | nil => simp [patch, hk]
          | cons h hs =>
            have := hge h (List.mem_cons_self ..)
            have e : h.oldStart - k = (h.oldStart - (k + 1)) + 1 := by omega
            simp [patch, e, hk]
        rw [before, later]
        intro h hm
        exact walk_start ops (k + 1) (j + 1) none (k + 1) (by simp) h hm
      | some h =>
        obtain ⟨h1, h2, h3⟩ := ho
        simp only [walk, Option.toList_some, List.cons_append, List.nil_append, target]
        simp only [patch]
        have e0 : h.oldStart - k = 0 := by omega
        rw [e0, List.take_zero, List.nil_append, h2]
        have before : ∀ hs : List Hunk, (∀ g ∈ hs, i + 1 ≤ g.oldStart) →
            patch a b i hs = x :: patch a b (i + 1) hs := by
          intro hs hge
          have hk : a.drop i = x :: a.drop (i + 1) := by
            rw [hat'.old]; exact hat.old
          cases hs with
          | nil => simp [patch, hk]
          | cons g hs =>
            have := hge g (List.mem_cons_self ..)
            have e : g.oldStart - i = (g.oldStart - (i + 1)) + 1 := by omega
            simp [patch, e, hk]
        rw [before, later]
        intro g hm
        exact walk_start ops (i + 1) (j + 1) none (i + 1) (by simp) g hm
    | del x =>
      have hat' : At a b ops (i + 1) j := ⟨drop_next hat.old, hat.new⟩
      cases cur with
      | none =>
        simp only [Open] at ho
        have later := ih (i + 1) j k (some ⟨i, 1, j, 0⟩) hat'
          ⟨ho.symm, by simp, by simp⟩
        simpa [walk, target] using later
      | some h =>
        obtain ⟨h1, h2, h3⟩ := ho
        have later := ih (i + 1) j k (some { h with oldLen := h.oldLen + 1 }) hat'
          ⟨h1, by simp; omega, by simpa using h3⟩
        simpa [walk, target] using later
    | ins y =>
      have hat' : At a b ops i (j + 1) := ⟨hat.old, drop_next hat.new⟩
      have hj : b.drop j = y :: target ops := hat.new
      cases cur with
      | none =>
        simp only [Open] at ho
        have later := ih i (j + 1) k (some ⟨i, 0, j, 1⟩) hat'
          ⟨ho.symm, by simp, by simp⟩
        simpa [walk, target, hj] using later
      | some h =>
        obtain ⟨h1, h2, h3⟩ := ho
        have later := ih i (j + 1) k (some { h with newLen := h.newLen + 1 }) hat'
          ⟨h1, by simpa using h2, by simp; omega⟩
        have grow : (b.drop h.newStart).take (h.newLen + 1) =
            (b.drop h.newStart).take h.newLen ++ [y] := by
          rw [List.take_add_one, List.getElem?_drop, h3]
          have : b[j]? = some y := by
            have := congrArg List.head? hj
            simpa [List.head?_drop] using this
          simp [this]
        simpa [walk, target, grow] using later
where
  walk_start (ops : List (Op α)) (i j : Nat) (cur : Option Hunk) (k : Nat)
      (hk : k ≤ i ∧ ∀ h, cur = some h → k ≤ h.oldStart) :
      ∀ g ∈ walk ops i j cur, k ≤ g.oldStart := by
    induction ops generalizing i j cur with
    | nil =>
      intro g hg
      simp [walk] at hg
      exact hk.2 g hg
    | cons o ops ih =>
      intro g hg
      cases o with
      | keep x =>
        simp only [walk, List.mem_append, Option.mem_toList] at hg
        rcases hg with hg | hg
        · exact hk.2 g hg
        · exact ih (i + 1) (j + 1) none ⟨by omega, by simp⟩ g hg
      | del x =>
        simp only [walk] at hg
        refine ih (i + 1) j _ ⟨by omega, ?_⟩ g hg
        intro h e
        cases e
        cases cur with
        | none => simpa using hk.1
        | some c => simpa using hk.2 c rfl
      | ins y =>
        simp only [walk] at hg
        refine ih i (j + 1) _ ⟨hk.1, ?_⟩ g hg
        intro h e
        cases e
        cases cur with
        | none => simpa using hk.1
        | some c => simpa using hk.2 c rfl

/-- **The hunks rebuild the new text from the old one.** -/
theorem patch_hunks (ops : List (Op α)) :
    patch (source ops) (target ops) 0 (hunks ops) = target ops := by
  simpa [hunks] using patch_walk (source ops) (target ops) ops 0 0 0 none
    ⟨rfl, rfl⟩ rfl

/-! ## Signs -/

inductive Kind where
  | add
  | change
  | delete
deriving DecidableEq, Repr

/-- The signs of one hunk in a buffer of `n` lines, lines counted from 0.  A
deletion marks the line that follows it, or the last line at the end. -/
def signsOf (n : Nat) (h : Hunk) : List (Nat × Kind) :=
  if h.newLen = 0 then [(min h.newStart (n - 1), .delete)]
  else (List.range h.newLen).map fun k =>
    (h.newStart + k, if h.oldLen = 0 then .add else .change)

def signs (ops : List (Op α)) : List (Nat × Kind) :=
  (hunks ops).flatMap (signsOf (target ops).length)

theorem walk_new (ops : List (Op α)) (i j n : Nat) (cur : Option Hunk)
    (hn : j + (target ops).length = n)
    (hc : ∀ h, cur = some h → h.newStart + h.newLen = j) :
    ∀ g ∈ walk ops i j cur, g.newStart + g.newLen ≤ n := by
  induction ops generalizing i j cur with
  | nil =>
    intro g hg
    simp [walk] at hg
    have := hc g hg
    simp [target] at hn
    omega
  | cons o ops ih =>
    intro g hg
    cases o with
    | keep x =>
      simp only [walk, List.mem_append, Option.mem_toList] at hg
      rcases hg with hg | hg
      · have := hc g hg
        simp [target] at hn
        omega
      · exact ih (i + 1) (j + 1) none (by simp [target] at hn; omega) (by simp) g hg
    | del x =>
      simp only [walk] at hg
      refine ih (i + 1) j _ (by simpa [target] using hn) ?_ g hg
      intro h e
      cases e
      cases cur with
      | none => simp
      | some c => simpa using hc c rfl
    | ins y =>
      simp only [walk] at hg
      refine ih i (j + 1) _ (by simp [target] at hn; omega) ?_ g hg
      intro h e
      cases e
      cases cur with
      | none => simp
      | some c =>
        have := hc c rfl
        simp
        omega

/-- Every sign is on a line of the buffer (line 0 of an empty one). -/
theorem sign_in_range (ops : List (Op α)) (s : Nat × Kind) (h : s ∈ signs ops) :
    s.1 < max 1 (target ops).length := by
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp h
  have := walk_new ops 0 0 (target ops).length none (by simp) (by simp) g hg
  unfold signsOf at hs
  split at hs
  · simp at hs
    subst hs
    simp only
    omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    simp at hk ⊢
    omega

theorem walk_nil_iff (ops : List (Op α)) (i j : Nat) (cur : Option Hunk) :
    walk ops i j cur = [] ↔ cur = none ∧ cost ops = 0 := by
  induction ops generalizing i j cur with
  | nil => cases cur <;> simp [walk, cost]
  | cons o ops ih => cases o <;> cases cur <;> simp [walk, cost, ih]

theorem cost_zero (ops : List (Op α)) (h : cost ops = 0) : source ops = target ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih => cases o <;> simp [cost, source, target] at h ⊢ <;> exact ih h

theorem signsOf_ne_nil (n : Nat) (h : Hunk) : signsOf n h ≠ [] := by
  unfold signsOf
  split <;> simp [*]

theorem lcs_self (a : List α) : lcs a a = a.length := by
  induction a with
  | nil => simp [lcs_nil_left]
  | cons x a ih => rw [lcs_cons, ite_eq_left rfl, ih]; rfl

/-- **Nothing is drawn exactly when the texts are equal**, within the cap. -/
theorem signs_nil_iff (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    signs (trimmed cap a b) = [] ↔ a = b := by
  have hs := trimmed_sound cap a b
  have h1 : signs (trimmed cap a b) = [] ↔ cost (trimmed cap a b) = 0 := by
    have : signs (trimmed cap a b) = [] ↔ hunks (trimmed cap a b) = [] := by
      unfold signs
      cases hunks (trimmed cap a b) with
      | nil => simp
      | cons g gs => simp [signsOf_ne_nil]
    rw [this, hunks, walk_nil_iff]
    simp
  rw [h1]
  constructor
  · intro hc
    have := cost_zero _ hc
    rwa [hs.1, hs.2] at this
  · intro e
    subst e
    rw [trimmed_minimal cap a a h]
    have := lcs_self a
    simp [dist, this]
    omega

/-! ## The blob that arrives later

`index` counts the writes of the index; the content of version `n` is `n`.
The stamp of a file is the version.  A request remembers the stamp it was
made at; git reads the index at some moment after that, so the reply may hold
a newer version, never an older one.
-/

structure Screen where
  index : Nat
  buffer : Nat
  /-- stamp the blob is filed under, and the blob -/
  base : Option (Nat × Nat)
  /-- stamp of the request in flight -/
  asked : Option Nat
  shown : Option (Nat × Nat)

inductive Event where
  | edit
  | write
  | check
  | reply (read : Nat)
  | idle

def Screen.step (s : Screen) : Event → Screen
  | .edit => { s with buffer := s.buffer + 1 }
  | .write => { s with index := s.index + 1 }
  | .check =>
    if s.base.map (·.1) = some s.index ∨ s.asked = some s.index then s
    else { s with asked := some s.index }
  | .reply read =>
    match s.asked with
    | none => s
    | some stamp =>
      { s with base := some (stamp, max stamp (min read s.index)), asked := none }
  | .idle => { s with shown := s.base.map fun b => (b.2, s.buffer) }

def start : Screen := ⟨0, 0, none, none, none⟩

def run (es : List Event) : Screen := es.foldl Screen.step start

/-- A blob filed under the current stamp is the current one. -/
def Honest (s : Screen) : Prop :=
  (∀ stamp blob, s.base = some (stamp, blob) → stamp ≤ blob ∧ blob ≤ s.index) ∧
  (∀ stamp, s.asked = some stamp → stamp ≤ s.index)

theorem honest_step (s : Screen) (e : Event) (h : Honest s) : Honest (s.step e) := by
  obtain ⟨hb, ha⟩ := h
  cases e with
  | edit => exact ⟨hb, ha⟩
  | write =>
    refine ⟨fun a b e => ?_, fun a e => ?_⟩
    · have := hb a b e; simp only [Screen.step]; omega
    · have := ha a e; simp only [Screen.step]; omega
  | check =>
    simp only [Screen.step]
    split
    · exact ⟨hb, ha⟩
    · exact ⟨hb, fun a e => by simp at e; simp; omega⟩
  | reply read =>
    simp only [Screen.step]
    split
    · exact ⟨hb, ha⟩
    · rename_i stamp hs
      have := ha stamp hs
      refine ⟨fun a b e => ?_, fun a e => by simp at e⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      simp only
      omega
  | idle => exact ⟨hb, ha⟩

theorem honest_run (es : List Event) : Honest (run es) := by
  have : ∀ (es : List Event) (s : Screen), Honest s → Honest (es.foldl Screen.step s) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (honest_step s e h)
  exact this es start ⟨by simp [start], by simp [start]⟩

/-- What the triggers do once everything is quiet: check, the reply, the idle
redraw.  Twice, for a request that was already in flight. -/
def settle (s : Screen) : Screen :=
  [Event.check, .reply s.index, .check, .reply s.index, .idle].foldl Screen.step s

/-- **After any history, the settled screen shows the current index against
the current buffer.** -/
theorem settled_is_current (es : List Event) :
    (settle (run es)).shown = some ((run es).index, (run es).buffer) := by
  have h := honest_run es
  generalize run es = s at h ⊢
  obtain ⟨index, buffer, base, asked, shown⟩ := s
  obtain ⟨hb, ha⟩ := h
  simp only at hb ha
  cases base with
  | none =>
    cases asked with
    | none => simp [settle, Screen.step]
    | some a =>
      have := ha a rfl
      by_cases e : a = index
      · simp [settle, Screen.step, e]
      · simp [settle, Screen.step, e]
        try (split <;> omega)
  | some p =>
    obtain ⟨stamp, blob⟩ := p
    have := hb stamp blob rfl
    by_cases e : stamp = index
    · have : blob = index := by omega
      cases asked with
      | none => simp [settle, Screen.step, e, this]
      | some a =>
        have := ha a rfl
        by_cases e' : a = index
        · simp [settle, Screen.step, e, e', ‹blob = index›]
        · have e2 : ¬ index = a := fun h => e' h.symm
          simp [settle, Screen.step, e, e', ‹blob = index›]
          try (split <;> omega)
    · cases asked with
      | none => simp [settle, Screen.step, e]
      | some a =>
        have := ha a rfl
        by_cases e' : a = index
        · simp [settle, Screen.step, e, e']
        · simp [settle, Screen.step, e, e']
          try (split <;> omega)

/-- The tempting version: file the blob under the stamp seen when it arrives. -/
def Screen.lateStamp (s : Screen) : Event → Screen
  | .reply read =>
    match s.asked with
    | none => s
    | some stamp =>
      { s with base := some (s.index, max stamp (min read s.index)), asked := none }
  | e => s.step e

/-- A write between the read and the reply is then never fetched: the screen
keeps the old blob for good. -/
theorem late_stamp_stays_stale :
    ([Event.check, .write, .reply 0, .check, .reply 1, .idle].foldl
        Screen.lateStamp start).shown = some (0, 0) := by
  decide

/-! ## The waits in a trace

The trace notes when a buffer's signs are to be drawn (`sched`) and when they
are (`settle`).  Every wait must begin once and end once. -/

inductive Noted where
  | sched (b : Nat)
  | settle (b : Nat)

structure Waits where
  open_ : List Nat
  /-- `true` a begin, `false` an end, oldest first -/
  log : List (Bool × Nat)

def Waits.step (s : Waits) : Noted → Waits
  | .sched b => if b ∈ s.open_ then s else ⟨b :: s.open_, s.log ++ [(true, b)]⟩
  | .settle b =>
    if b ∈ s.open_ then ⟨s.open_.filter (· != b), s.log ++ [(false, b)]⟩ else s

def waits (es : List Noted) : Waits := es.foldl Waits.step ⟨[], []⟩

def Balanced (s : Waits) : Prop :=
  ∀ b, s.log.count (true, b) = s.log.count (false, b) + (if b ∈ s.open_ then 1 else 0)

theorem balanced_step (s : Waits) (e : Noted) (h : Balanced s) : Balanced (s.step e) := by
  intro c
  have hc := h c
  cases e with
  | sched b =>
    simp only [Waits.step]
    split
    · exact hc
    · rename_i hb
      by_cases e : c = b
      · subst e
        simp [hb] at hc
        simp [List.count_append, hc]
      · have e' : ¬ b = c := fun x => e x.symm
        simp [List.count_append, List.count_cons, e, e', hc]
  | settle b =>
    simp only [Waits.step]
    split
    · rename_i hb
      by_cases e : c = b
      · subst e
        simp [hb] at hc
        simp [List.count_append, hc]
      · have e' : ¬ b = c := fun x => e x.symm
        simp [List.count_append, List.count_cons, e, e', hc]
    · exact hc

/-- **Every wait has one begin and one end**, or one begin while it is still
open, after any order of events. -/
theorem waits_are_balanced (es : List Noted) : Balanced (waits es) := by
  have : ∀ (es : List Noted) (s : Waits), Balanced s → Balanced (es.foldl Waits.step s) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (balanced_step s e h)
  exact this es _ (by intro b; simp)

theorem a_settled_buffer_is_not_waiting (es : List Noted) (b : Nat) :
    b ∉ (waits (es ++ [.settle b])).open_ := by
  simp only [waits, List.foldl_append, List.foldl_cons, List.foldl_nil, Waits.step]
  split
  · simp
  · assumption

/-! ## How long to stay idle first

A buffer whose last update was quick is looked at after `fast`; one whose
last update was slow after `slow`, so that it does not sit between two
keystrokes.  One timer serves every pending buffer (times in milliseconds,
costs in microseconds). -/

def delay (fast slow limit : Nat) : Option Nat → Nat
  | some cost => if limit < cost then slow else min fast slow
  | none => min fast slow

theorem delay_at_most_slow (fast slow limit : Nat) (cost : Option Nat) :
    delay fast slow limit cost ≤ slow := by
  unfold delay
  split
  · split <;> omega
  · omega

theorem a_slow_buffer_waits (fast slow limit cost : Nat) (h : limit < cost) :
    delay fast slow limit (some cost) = slow := by
  simp [delay, h]

inductive Arm where
  /-- a buffer that needs this delay is noted -/
  | sched (d : Nat)
  | run

structure Timer where
  pending : List Nat
  armed : Option Nat

def Timer.step (s : Timer) : Arm → Timer
  | .sched d => ⟨d :: s.pending, some (match s.armed with | some a => max a d | none => d)⟩
  | .run => ⟨[], none⟩

def timer (es : List Arm) : Timer := es.foldl Timer.step ⟨[], none⟩

/-- The timer waits as long as the slowest pending buffer asks, no longer. -/
def Exact (s : Timer) : Prop :=
  (∀ d ∈ s.pending, ∃ a, s.armed = some a ∧ d ≤ a) ∧
  (∀ a, s.armed = some a → a ∈ s.pending)

theorem exact_step (s : Timer) (e : Arm) (h : Exact s) : Exact (s.step e) := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | run => exact ⟨by simp [Timer.step], by simp [Timer.step]⟩
  | sched d =>
    cases ha : s.armed with
    | none =>
      have : s.pending = [] := by
        cases hp : s.pending with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, e, _⟩ := h1 x (by simp [hp])
          rw [ha] at e
          cases e
      exact ⟨by simp [Timer.step, ha, this], by simp [Timer.step, ha]⟩
    | some a =>
      constructor
      · intro x hx
        refine ⟨max a d, by simp [Timer.step, ha], ?_⟩
        simp only [Timer.step, List.mem_cons] at hx
        rcases hx with hx | hx
        · omega
        · obtain ⟨a', e, hle⟩ := h1 x hx
          rw [ha] at e
          cases e
          omega
      · intro m hm
        simp only [Timer.step, ha, Option.some.injEq] at hm
        have ham := h2 a ha
        simp only [Timer.step, List.mem_cons]
        by_cases hd : a ≤ d
        · left; omega
        · right
          have : m = a := by omega
          rw [this]; exact ham

/-- **No buffer is looked at early, and none waits for more than the slowest
of them needs**, after any order of events. -/
theorem the_timer_is_exact (es : List Arm) : Exact (timer es) := by
  have : ∀ (es : List Arm) (s : Timer), Exact s → Exact (es.foldl Timer.step s) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (exact_step s e h)
  exact this es _ ⟨by simp, by simp⟩

/-- Letting the first buffer's delay stand runs a slow one too early. -/
def firstComes (s : Timer) : Arm → Timer
  | .sched d => ⟨d :: s.pending, some (s.armed.getD d)⟩
  | .run => ⟨[], none⟩

theorem first_come_runs_a_slow_buffer_early :
    ([Arm.sched 10, .sched 100].foldl firstComes ⟨[], none⟩).armed = some 10 := by
  decide

end Tuned.GitGutter
