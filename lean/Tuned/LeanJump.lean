/-
# Where a name of a Lean file is declared

The Lisp is `tuned-lean--name-parts`, `tuned-lean--walk`,
`tuned-lean--resolve` and `tuned-lean--lookup` in
`../../lisp/tuned-lean.el`, behind `C-]` and `M-.`.

A file is read as a list of events: scopes opened and closed, and names
declared.  Each declaration gets its full name from the scopes open there,
and a name under the cursor is looked up among the full names.

## Goals

* J1 A name is cut at its dots and nowhere else; a dot inside `«...»` is
  part of the name.
* J2 A scope that is closed leaves no trace: what follows it is named as if
  it had not been there.
* J3 A declaration's full name ends with the name as written.
* J4 What is found is a declaration whose full name ends with the name
  asked for, and if there is one, something is found.
* J5 The namespace nearest to the cursor wins.
* J6 A namespace line is shown only when nothing else has the name.
* J7 The buffer comes before the other files, and the whole name before the
  field of a local (`p.chars`).

The note under the cursor (`tuned-lean-doc`) asks a stricter question, what
is visible here, and shows the head of the declaration it finds.

* V1 No `open` outlives the section or namespace it was written in.
* V2 An `open ... in` ends with the declaration after it.
* V3 Only a name spelled out from an enclosing namespace or an opened one is
  shown, never a namespace line; the nearest namespace wins.
* V5 The quote of a character literal `'"'` opens no string, so that no
  declaration after one is read as part of a string.
* V4 The signature is the start of the declaration's text, cut at the first
  place outside brackets where its body begins, and nowhere earlier.
-/

namespace Tuned.LeanJump

abbrev Part := List Char
abbrev Name := List Part

/-! ## Cutting a name -/

def flush (cur : List Char) : Name := if cur = [] then [] else [cur]

/-- `quoted` says whether a `«` is open; `cur` is the part being read. -/
def go : Bool → List Char → List Char → Name
  | _, cur, [] => flush cur
  | true, cur, c :: r =>
    if c = '»' then (cur ++ [c]) :: go false [] r else go true (cur ++ [c]) r
  | false, cur, c :: r =>
    if c = '.' then flush cur ++ go false [] r
    else if c = '«' then flush cur ++ go true [c] r
    else go false (cur ++ [c]) r

def parts (s : List Char) : Name := go false [] s

theorem mem_flush (cur p : List Char) (h : p ∈ flush cur) : p ≠ [] := by
  unfold flush at h
  split at h
  · cases h
  · rename_i hc; simp only [List.mem_singleton] at h; subst h; exact hc

theorem go_ne (s : List Char) : ∀ (q : Bool) (cur : List Char),
    ∀ p ∈ go q cur s, p ≠ [] := by
  induction s with
  | nil => intro q cur p h; cases q <;> exact mem_flush _ _ (by simpa [go] using h)
  | cons c r ih =>
    intro q cur p h
    cases q with
    | true =>
      simp only [go] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact ih _ _ _ h
      · exact ih _ _ _ h
    | false =>
      simp only [go] at h
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact mem_flush _ _ h
        · exact ih _ _ _ h
      · split at h
        · rcases List.mem_append.mp h with h | h
          · exact mem_flush _ _ h
          · exact ih _ _ _ h
        · exact ih _ _ _ h

theorem parts_nonempty (s : List Char) : ∀ p ∈ parts s, p ≠ [] :=
  go_ne s false []

theorem flush_flatten (cur : List Char) : (flush cur).flatten = cur := by
  unfold flush; split <;> simp_all

theorem go_plain (s : List Char) (h : '«' ∉ s) : ∀ cur : List Char,
    (go false cur s).flatten = cur ++ s.filter (· != '.') := by
  induction s with
  | nil => intro cur; simp [go, flush_flatten]
  | cons c r ih =>
    intro cur
    have hc : c ≠ '«' := fun e => h (by simp [e])
    have hr : '«' ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    simp only [go]
    split
    · rename_i hd; simp [flush_flatten, ih hr, hd]
    · rename_i hd
      simp [ih hr, hd]

/-- **J1**: without `«...»`, only the dots are dropped. -/
theorem parts_plain (s : List Char) (h : '«' ∉ s) :
    (parts s).flatten = s.filter (· != '.') := by
  simpa [parts] using go_plain s h []

/-! ## Scopes -/

/-- A frame is a namespace part, or `none` for a section or `mutual`. -/
abbrev Frame := Option Part

inductive Ev
  | push (frames : List Frame)
  | pop (n : Nat)
  | decl (name : Name) (isNs : Bool) (place : Nat)

structure Decl where
  full : Name
  place : Nat
  isNs : Bool
  deriving DecidableEq

def scopeOf (stack : List Frame) : Name := stack.filterMap id

def rootMark : Part := "_root_".toList

/-- The full name of `name` declared where `scope` is open. -/
def qualify (scope : Name) : Name → Name
  | [] => scope
  | p :: r => if p = rootMark then r else scope ++ p :: r

/-- **J3.** -/
theorem qualify_suffix (scope : Name) (p : Part) (r : Name) (h : p ≠ rootMark) :
    (p :: r) <:+ qualify scope (p :: r) := by
  simp only [qualify, ite_eq_right h]
  exact List.suffix_append _ _

def step (stack : List Frame) : Ev → List Frame
  | .push f => stack ++ f
  | .pop n => stack.take (stack.length - n)
  | .decl .. => stack

def run (stack : List Frame) (es : List Ev) : List Frame := es.foldl step stack

def walk : List Frame → List Ev → List Decl
  | _, [] => []
  | s, .decl n ns at_ :: r => ⟨qualify (scopeOf s) n, at_, ns⟩ :: walk s r
  | s, e :: r => walk (step s e) r

theorem walk_append (xs ys : List Ev) : ∀ s,
    walk s (xs ++ ys) = walk s xs ++ walk (run s xs) ys := by
  induction xs with
  | nil => intro s; rfl
  | cons e r ih =>
    intro s
    cases e <;> simp [walk, run, step, ih]

/-- Events whose scopes are all closed again, each by as many names as
opened it. -/
inductive Closed : List Ev → Prop
  | nil : Closed []
  | decl (n ns at_) : Closed [.decl n ns at_]
  | append {a b} : Closed a → Closed b → Closed (a ++ b)
  | block (f) {inner} : Closed inner →
      Closed (.push f :: (inner ++ [.pop f.length]))

theorem run_closed {es : List Ev} (h : Closed es) : ∀ s, run s es = s := by
  induction h with
  | nil => intro s; rfl
  | decl => intro s; rfl
  | append _ _ iha ihb =>
    intro s
    simp only [run, List.foldl_append]
    change run (run s _) _ = s
    rw [iha, ihb]
  | block f _ ih =>
    intro s
    simp only [run, List.foldl_cons, List.foldl_append, List.foldl_nil]
    change step (run (s ++ f) _) (.pop f.length) = s
    rw [ih]
    simp [step]

/-- **J2.** -/
theorem closed_leaves_no_trace (s : List Frame) (a b : List Ev) (h : Closed a) :
    walk s (a ++ b) = walk s a ++ walk s b := by
  rw [walk_append, run_closed h]

/-! ## Looking a name up -/

/-- The declarations named `scope.take k ++ q`, for the largest `k` that
has any. -/
def scoped_ (ds : List Decl) (scope q : Name) : Nat → List Decl
  | 0 => ds.filter (·.full == q)
  | k + 1 =>
    let hits := ds.filter (·.full == scope.take (k + 1) ++ q)
    if hits.isEmpty then scoped_ ds scope q k else hits

def tier (ds : List Decl) (scope q : Name) : List Decl :=
  let hits := scoped_ ds scope q scope.length
  if hits.isEmpty then ds.filter (fun d => q.isSuffixOf d.full) else hits

def prefer (l : List Decl) : List Decl :=
  let real := l.filter (!·.isNs)
  if real.isEmpty then l else real

def resolve (ds : List Decl) (scope q : Name) : List Decl :=
  prefer (tier ds scope q)

theorem mem_prefer (l : List Decl) (d : Decl) (h : d ∈ prefer l) : d ∈ l := by
  unfold prefer at h
  dsimp only at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

theorem prefer_nil (l : List Decl) : prefer l = [] ↔ l = [] := by
  unfold prefer
  dsimp only
  split
  · rfl
  · rename_i h
    constructor
    · intro e; simp [e] at h
    · intro e; subst e; rfl

/-- **J6.** -/
theorem prefer_real (l : List Decl) (e : Decl) (he : e ∈ l) (hr : e.isNs = false) :
    ∀ d ∈ prefer l, d.isNs = false := by
  intro d hd
  have hm : e ∈ l.filter (!·.isNs) := List.mem_filter.mpr ⟨he, by simp [hr]⟩
  have hn : (l.filter (!·.isNs)).isEmpty = false := by
    cases h : l.filter (!·.isNs) with
    | nil => simp [h] at hm
    | cons => rfl
  simp only [prefer, hn] at hd
  simpa using (List.mem_filter.mp hd).2

theorem scoped_sound (ds : List Decl) (scope q : Name) (k : Nat) (d : Decl)
    (h : d ∈ scoped_ ds scope q k) :
    d ∈ ds ∧ ∃ j, j ≤ k ∧ d.full = scope.take j ++ q := by
  induction k with
  | zero =>
    simp only [scoped_, List.mem_filter, beq_iff_eq] at h
    exact ⟨h.1, 0, Nat.le_refl 0, by simpa using h.2⟩
  | succ k ih =>
    simp only [scoped_] at h
    split at h
    · obtain ⟨hd, j, hj, he⟩ := ih h
      exact ⟨hd, j, Nat.le_succ_of_le hj, he⟩
    · rw [List.mem_filter, beq_iff_eq] at h
      exact ⟨h.1, k + 1, Nat.le_refl _, h.2⟩

theorem scoped_nearest (ds : List Decl) (scope q : Name) (k n : Nat) (d : Decl)
    (hk : k ≤ n) (hd : d ∈ ds) (he : d.full = scope.take k ++ q) :
    scoped_ ds scope q n ≠ [] ∧
      ∀ e ∈ scoped_ ds scope q n,
        ∃ j, k ≤ j ∧ j ≤ n ∧ e.full = scope.take j ++ q := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    have hm : d ∈ scoped_ ds scope q 0 := by
      simp only [scoped_, List.mem_filter, beq_iff_eq]
      exact ⟨hd, by simpa using he⟩
    refine ⟨List.ne_nil_of_mem hm, fun e h => ?_⟩
    obtain ⟨-, j, hj, hf⟩ := scoped_sound _ _ _ _ _ h
    exact ⟨j, Nat.zero_le _, hj, hf⟩
  | succ n ih =>
    simp only [scoped_]
    split
    · rename_i hempty
      have hlt : k ≤ n := by
        rcases Nat.lt_or_ge k (n + 1) with h | h
        · omega
        · have : k = n + 1 := by omega
          subst this
          have hm : d ∈ ds.filter (·.full == scope.take (n + 1) ++ q) :=
            List.mem_filter.mpr ⟨hd, by simp [he]⟩
          rw [List.isEmpty_iff.mp hempty] at hm
          cases hm
      obtain ⟨hne, hall⟩ := ih hlt
      refine ⟨hne, fun e h => ?_⟩
      obtain ⟨j, h1, h2, h3⟩ := hall e h
      exact ⟨j, h1, by omega, h3⟩
    · rename_i hne
      refine ⟨fun e => hne (by simp [e]), fun e h => ?_⟩
      rw [List.mem_filter, beq_iff_eq] at h
      exact ⟨n + 1, hk, Nat.le_refl _, h.2⟩

/-- **J4**, soundness. -/
theorem resolve_sound (ds : List Decl) (scope q : Name) (d : Decl)
    (h : d ∈ resolve ds scope q) : d ∈ ds ∧ q <:+ d.full := by
  have h := mem_prefer _ _ h
  unfold tier at h
  dsimp only at h
  split at h
  · rw [List.mem_filter, List.isSuffixOf_iff_suffix] at h
    exact h
  · obtain ⟨hd, j, -, he⟩ := scoped_sound _ _ _ _ _ h
    exact ⟨hd, he ▸ List.suffix_append _ _⟩

/-- **J4**, completeness. -/
theorem resolve_complete (ds : List Decl) (scope q : Name) (d : Decl)
    (hd : d ∈ ds) (hs : q <:+ d.full) : resolve ds scope q ≠ [] := by
  rw [resolve, Ne, prefer_nil]
  unfold tier
  dsimp only
  split
  · exact List.ne_nil_of_mem
      (List.mem_filter.mpr ⟨hd, List.isSuffixOf_iff_suffix.mpr hs⟩)
  · rename_i h
    intro e; exact h (by simp [e])

/-- **J5.** -/
theorem resolve_nearest (ds : List Decl) (scope q : Name) (k : Nat) (d : Decl)
    (hk : k ≤ scope.length) (hd : d ∈ ds) (he : d.full = scope.take k ++ q) :
    ∀ e ∈ resolve ds scope q,
      ∃ j, k ≤ j ∧ j ≤ scope.length ∧ e.full = scope.take j ++ q := by
  intro e h
  obtain ⟨hne, hall⟩ := scoped_nearest ds scope q k scope.length d hk hd he
  have h := mem_prefer _ _ h
  unfold tier at h
  dsimp only at h
  split at h
  · rename_i hempty
    exact absurd (List.isEmpty_iff.mp hempty) hne
  · exact hall e h

/-- Whether `q` reads as a field of a local, `p.chars`: several parts, the
first of them starting with a small letter. -/
def lowerHead : Name → Bool
  | (c :: _) :: _ :: _ => c.isLower
  | _ => false

/-- The names to try, in order. -/
def attempts (q : Name) : List Name :=
  if q = [] then []
  else q :: (if lowerHead q then q.getLast?.toList.map ([·]) else [])

/-- The first source that knows the first name any source knows. -/
def lookup (sources : List (List Decl)) (scope q : Name) : List Decl :=
  (((attempts q).flatMap fun a => sources.map fun ds => resolve ds scope a).find?
    (!·.isEmpty)).getD []

/-- **J7**: the buffer first. -/
theorem lookup_buffer_first (buf : List Decl) (rest : List (List Decl))
    (scope q : Name) (hq : q ≠ []) (h : resolve buf scope q ≠ []) :
    lookup (buf :: rest) scope q = resolve buf scope q := by
  have hn : (resolve buf scope q).isEmpty = false := by
    cases e : resolve buf scope q with
    | nil => exact absurd e h
    | cons => rfl
  simp [lookup, attempts, hq, hn]

/-- **J7**: when some source knows the whole name, that is what is found. -/
theorem lookup_whole_first (sources : List (List Decl)) (scope q : Name)
    (ds : List Decl) (hds : ds ∈ sources) (d : Decl) (hd : d ∈ ds)
    (hq : q ≠ []) (hs : q <:+ d.full) :
    lookup sources scope q ≠ [] ∧ ∀ e ∈ lookup sources scope q, q <:+ e.full := by
  have hr := resolve_complete ds scope q d hd hs
  unfold lookup attempts
  rw [ite_eq_right hq, List.flatMap_cons, List.find?_append]
  cases h : (sources.map fun ds => resolve ds scope q).find? (!·.isEmpty) with
  | none =>
    rw [List.find?_eq_none] at h
    have := h _ (List.mem_map.mpr ⟨ds, hds, rfl⟩)
    simp at this
    exact absurd this hr
  | some l =>
    have hne := List.find?_some h
    obtain ⟨ds', -, hl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    refine ⟨?_, ?_⟩
    · intro e
      simp at e
      rw [e] at hne
      cases hne
    · intro e he
      simp at he
      rw [← hl] at he
      exact (resolve_sound _ _ _ _ he).2

/-- **J4** across the sources: nothing is made up. -/
theorem lookup_sound (sources : List (List Decl)) (scope q : Name) (d : Decl)
    (h : d ∈ lookup sources scope q) :
    ∃ ds ∈ sources, d ∈ ds ∧ ∃ a ∈ attempts q, a <:+ d.full := by
  unfold lookup at h
  cases hf : ((attempts q).flatMap fun a =>
      sources.map fun ds => resolve ds scope a).find? (!·.isEmpty) with
  | none => rw [hf] at h; cases h
  | some l =>
    rw [hf] at h
    obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hd, hs⟩ := resolve_sound _ _ _ _ h
    exact ⟨ds, hds, hd, a, ha, hs⟩

/-! ## What is opened -/

/-- The life of an `open`: for the rest of its scope, or (`open ... in`) until
the declaration after the next one. -/
inductive Life
  | scope
  | fresh
  | used
  deriving DecidableEq

structure Opened where
  depth : Nat
  name : Name
  life : Life
  deriving DecidableEq

inductive OEv
  | push (n : Nat)
  | pop (n : Nat)
  | decl
  | opens (names : List Name) (isIn : Bool)

structure OState where
  depth : Nat
  opened : List Opened

def age (o : Opened) : Option Opened :=
  match o.life with
  | .scope => some o
  | .fresh => some { o with life := .used }
  | .used => none

def ostep (s : OState) : OEv → OState
  | .push n => { s with depth := s.depth + n }
  | .pop n =>
    { depth := s.depth - n,
      opened := s.opened.filter fun o => decide (o.depth ≤ s.depth - n) }
  | .decl => { s with opened := s.opened.filterMap age }
  | .opens ns isIn =>
    { s with opened := s.opened ++
        ns.map fun n => ⟨s.depth, n, if isIn then .fresh else .scope⟩ }

def orun (es : List OEv) : OState := es.foldl ostep ⟨0, []⟩

def openNames (es : List OEv) : List Name := (orun es).opened.map (·.name)

def Within (s : OState) : Prop := ∀ o ∈ s.opened, o.depth ≤ s.depth

theorem age_depth (o o' : Opened) (h : age o = some o') : o'.depth = o.depth := by
  unfold age at h
  split at h <;> simp at h <;> subst h <;> rfl

theorem ostep_within (s : OState) (e : OEv) (h : Within s) : Within (ostep s e) := by
  intro o ho
  cases e with
  | push n => exact Nat.le_trans (h o ho) (Nat.le_add_right _ _)
  | pop n =>
    simp only [ostep, List.mem_filter, decide_eq_true_eq] at ho ⊢
    exact ho.2
  | decl =>
    simp only [ostep, List.mem_filterMap] at ho ⊢
    obtain ⟨o', ho', ha⟩ := ho
    rw [age_depth _ _ ha]
    exact h o' ho'
  | opens ns isIn =>
    simp only [ostep, List.mem_append, List.mem_map] at ho ⊢
    rcases ho with ho | ⟨n, -, rfl⟩
    · exact h o ho
    · exact Nat.le_refl _

/-- **V1.** -/
theorem orun_within (es : List OEv) : Within (orun es) := by
  have : ∀ s, Within s → Within (es.foldl ostep s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (ostep_within s e h)
  exact this _ (by simp [Within])

/-- **V2**: two declarations later no `open ... in` is left. -/
theorem open_in_ends (s : OState) :
    ∀ o ∈ (ostep (ostep s .decl) .decl).opened, o.life = .scope := by
  intro o ho
  simp only [ostep, List.mem_filterMap] at ho
  obtain ⟨b, ⟨a, -, hab⟩, hbo⟩ := ho
  unfold age at hab hbo
  split at hab <;> simp at hab <;> subst hab <;> simp_all

/-! ## What is visible -/

/-- The namespaces a name may be spelled from: the enclosing ones, and each
opened one, alone or under an enclosing one. -/
def heads (scope : Name) (opened : List Name) : List Name :=
  (List.range (scope.length + 1)).flatMap fun k =>
    opened.map (scope.take k ++ ·)

def visible (ds : List Decl) (scope : Name) (opened : List Name) (q : Name) :
    List Decl :=
  let real := ds.filter (!·.isNs)
  let near := scoped_ real scope q scope.length
  if near.isEmpty then
    real.filter fun d => (heads scope opened).any (d.full == · ++ q)
  else near

/-- **V3**: what is shown is spelled out from where the cursor is. -/
theorem visible_sound (ds : List Decl) (scope : Name) (opened : List Name)
    (q : Name) (d : Decl) (h : d ∈ visible ds scope opened q) :
    d ∈ ds ∧ d.isNs = false ∧
      ∃ k, k ≤ scope.length ∧
        (d.full = scope.take k ++ q ∨
          ∃ o ∈ opened, d.full = scope.take k ++ o ++ q) := by
  unfold visible at h
  dsimp only at h
  split at h
  · rw [List.mem_filter, List.mem_filter] at h
    obtain ⟨⟨hd, hn⟩, ha⟩ := h
    rw [List.any_eq_true] at ha
    obtain ⟨p, hp, he⟩ := ha
    simp only [heads, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨k, hk, o, ho, rfl⟩ := hp
    exact ⟨hd, by simpa using hn, k, by omega, .inr ⟨o, ho, by simpa using he⟩⟩
  · obtain ⟨hd, j, hj, he⟩ := scoped_sound _ _ _ _ _ h
    rw [List.mem_filter] at hd
    exact ⟨hd.1, by simpa using hd.2, j, hj, .inl he⟩

/-- **V3**: the nearest namespace wins, over anything only opened. -/
theorem visible_nearest (ds : List Decl) (scope : Name) (opened : List Name)
    (q : Name) (k : Nat) (d : Decl) (hk : k ≤ scope.length) (hd : d ∈ ds)
    (hn : d.isNs = false) (he : d.full = scope.take k ++ q) :
    visible ds scope opened q ≠ [] ∧
      ∀ e ∈ visible ds scope opened q,
        ∃ j, k ≤ j ∧ j ≤ scope.length ∧ e.full = scope.take j ++ q := by
  have hd' : d ∈ ds.filter (!·.isNs) := List.mem_filter.mpr ⟨hd, by simp [hn]⟩
  obtain ⟨hne, hall⟩ :=
    scoped_nearest _ scope q k scope.length d hk hd' he
  have : (scoped_ (ds.filter (!·.isNs)) scope q scope.length).isEmpty = false := by
    cases h : scoped_ (ds.filter (!·.isNs)) scope q scope.length with
    | nil => exact absurd h hne
    | cons => rfl
  simp only [visible, this]
  exact ⟨hne, hall⟩

/-! ## The signature -/

def idChar (c : Char) : Bool := c.isAlphanum || "_'?!".toList.contains c

def opener (c : Char) : Bool := "([{⟨⦃".toList.contains c

def closer (c : Char) : Bool := ")]}⟩⦄".toList.contains c

/-- Whether the line that starts `s` ends the head: it is blank, begins a
new command at the margin, or begins a match arm. -/
def endsAtLine : List Char → Bool
  | [] => true
  | c :: r =>
    if c = ' ' || c = '\t' then
      match r.dropWhile (fun d => d = ' ' || d = '\t') with
      | [] => true
      | d :: _ => d = '\n' || d = '|'
    else true

/-- Whether the body begins at `s`, `word` saying that a name runs into it. -/
def stops (word : Bool) : List Char → Bool
  | ':' :: '=' :: _ => true
  | 'w' :: 'h' :: 'e' :: 'r' :: 'e' :: r => !word && !r.head?.any idChar
  | '\n' :: r => endsAtLine r
  | _ => false

def depthAfter (depth : Nat) (c : Char) : Nat :=
  if opener c then depth + 1 else if closer c then depth - 1 else depth

def sigLen (depth : Nat) (word : Bool) : List Char → Nat
  | [] => 0
  | c :: r =>
    if depth = 0 ∧ stops word (c :: r) = true then 0
    else sigLen (depthAfter depth c) (idChar c) r + 1

theorem sigLen_le (s : List Char) : ∀ depth word, sigLen depth word s ≤ s.length := by
  induction s with
  | nil => intro d w; simp [sigLen]
  | cons c r ih =>
    intro d w
    simp only [sigLen]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

/-- **V4**: a cut before the end is where a body begins, outside brackets. -/
theorem sigLen_stops (s : List Char) : ∀ depth word,
    sigLen depth word s < s.length →
      ∃ w, stops w (s.drop (sigLen depth word s)) = true := by
  induction s with
  | nil => intro d w h; simp [sigLen] at h
  | cons c r ih =>
    intro d w h
    by_cases hc : d = 0 ∧ stops w (c :: r) = true
    · exact ⟨w, by simp [sigLen, hc]⟩
    · simp only [sigLen, ite_eq_right hc, List.length_cons] at h ⊢
      simpa using ih _ _ (Nat.lt_of_succ_lt_succ h)

/-- **V4**: text with no body mark and no line break is kept whole. -/
theorem sigLen_whole (s : List Char) (h : ∀ c ∈ s, c ≠ ':' ∧ c ≠ 'w' ∧ c ≠ '\n') :
    ∀ depth word, sigLen depth word s = s.length := by
  induction s with
  | nil => intro d w; rfl
  | cons c r ih =>
    intro d w
    have hc := h c (by simp)
    have hs : stops w (c :: r) = false := by
      unfold stops
      split <;> simp_all
    simp [sigLen, hs, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## Character literals -/

/-- Whether a string is open after `s`: `open_` says one already is, `word`
that a name runs up to here.  Comments are not in this model. -/
def inString : Bool → Bool → List Char → Bool
  | open_, _, [] => open_
  | open_, _, '\\' :: d :: t => inString open_ (idChar d || d == '\\') t
  | true, _, c :: r => inString (c != '"') false r
  | false, false, '\'' :: '"' :: '\'' :: t => inString false true t
  | false, false, '\'' :: '\\' :: '"' :: '\'' :: t => inString false true t
  | false, _, c :: r => inString (c == '"') (idChar c) r

/-- **V5.** -/
theorem char_literal_opens_nothing (r : List Char) :
    inString false false ('\'' :: '"' :: '\'' :: r) = inString false true r := by
  simp [inString]

/-- A line with no quote at all leaves strings as they were. -/
theorem no_quote_no_change (b w : Bool) (s : List Char) (h : '"' ∉ s) :
    inString b w s = b := by
  have key : ∀ (c : Char) (r : List Char), '"' ∉ c :: r → c ≠ '"' ∧ '"' ∉ r :=
    fun c r h => ⟨fun e => h (by simp [e]), fun m => h (List.mem_cons_of_mem _ m)⟩
  induction b, w, s using inString.induct with
  | case1 => simp [inString]
  | case2 b w d t ih =>
    rw [inString.eq_2]
    exact ih (key _ _ (key _ _ h).2).2
  | case3 w c r hne ih =>
    obtain ⟨hc, hr⟩ := key _ _ h
    rw [inString.eq_3 _ _ _ hne, show (c != '"') = true by simpa using hc] at *
    exact ih hr
  | case4 t => exact absurd (by simp) h
  | case5 t => exact absurd (by simp) h
  | case6 w c r hne h1 h2 ih =>
    obtain ⟨hc, hr⟩ := key _ _ h
    rw [inString.eq_6 _ _ _ hne h1 h2, show (c == '"') = false by simpa using hc] at *
    exact ih hr

/-! ## `C-]` and the note: a definition, or syntax

`K` explains syntax and Lean's own names; `C-]` jumps to the project's.
One word can be both, as a `def left` beside the tactic `left`.

* M1 Where the cursor is on no name, only syntax can be meant.
* M2 A keyword is never a definition's name, except where one is declared.
* M3 A tactic name at the head of a tactic is the tactic.
* M4 Elsewhere a definition visible here wins.
* M5 Without `K` knowing the word, `C-]` jumps as it did before.
-/

inductive Meaning
  | definition
  | syntactic
  deriving DecidableEq

structure Word where
  /-- The cursor is on a name. -/
  name : Bool
  /-- A declaration keyword stands before it. -/
  declaring : Bool
  /-- It is a keyword. -/
  reserved : Bool
  /-- It stands where a tactic begins. -/
  head : Bool
  /-- `K` has documentation for it. -/
  known : Bool
  /-- A definition of the project is visible under this name. -/
  visible : Bool

def meaning (w : Word) : Meaning :=
  if !w.name then .syntactic
  else if w.declaring then .definition
  else if w.reserved then .syntactic
  else if w.head && w.known then .syntactic
  else if w.visible then .definition
  else if w.known then .syntactic
  else .definition

/-- **M1.** -/
theorem no_name_is_syntax (w : Word) (h : w.name = false) :
    meaning w = .syntactic := by simp [meaning, h]

/-- **M2.** -/
theorem keyword_is_syntax (w : Word) (hd : w.declaring = false)
    (hr : w.reserved = true) : meaning w = .syntactic := by
  cases hn : w.name <;> simp [meaning, hn, hd, hr]

/-- **M3.** -/
theorem tactic_head_is_syntax (w : Word) (hd : w.declaring = false)
    (hh : w.head = true) (hk : w.known = true) : meaning w = .syntactic := by
  cases hn : w.name <;> cases hr : w.reserved <;> simp [meaning, hn, hd, hr, hh, hk]

/-- **M4.** -/
theorem visible_definition_wins (w : Word) (hn : w.name = true)
    (hr : w.reserved = false) (hh : w.head = false) (hv : w.visible = true) :
    meaning w = .definition := by
  cases hd : w.declaring <;> simp [meaning, hn, hd, hr, hh, hv]

/-- **M5.** -/
theorem jump_kept (w : Word) (hn : w.name = true) (hr : w.reserved = false)
    (hk : w.known = false) : meaning w = .definition := by
  cases hd : w.declaring <;> cases hv : w.visible <;>
    simp [meaning, hn, hd, hr, hk, hv]

/-- `K` is asked only where there is no name, or for a word it knows or a
keyword. -/
theorem syntax_has_a_reason (w : Word) (h : meaning w = .syntactic) :
    w.name = false ∨ w.reserved = true ∨ w.known = true := by
  revert h
  cases hn : w.name <;> cases hr : w.reserved <;> cases hk : w.known <;>
    cases hd : w.declaring <;> cases hv : w.visible <;>
    simp [meaning, hn, hr, hk, hd, hv]

end Tuned.LeanJump
