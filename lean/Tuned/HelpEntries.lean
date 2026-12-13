/-
# `tuned-help`: printable keys and the written items

`tuned-help--printable-p` is the guard that decides whether a key event can
appear in the key list.  The model is the exact interval, so the theorem is
an equivalence rather than a one-way bound.

`tuned-help--written-items` turns the written groups into the flat list that
completion shows.  The model keeps the group and item order; the theorem
counts the result, so no item is lost or duplicated when the groups are
flattened.
-/

namespace Tuned.HelpEntries

def printable (event : Int) : Bool :=
  decide (33 ≤ event ∧ event ≤ 126)

theorem printable_iff (event : Int) :
    printable event = true ↔ 33 ≤ event ∧ event ≤ 126 := by
  simp [printable]

/-- One written key: the key, its description and the command it runs. -/
structure Spec where
  key : String
  description : String
  command : String
deriving DecidableEq, Repr

/-- A written group: its title and the specs belonging to it. -/
structure Group where
  title : String
  specs : List Spec
deriving DecidableEq, Repr

/-- One row of the completion list. -/
structure Item where
  group : String
  key : String
  description : String
  command : String
deriving DecidableEq, Repr

/-- `tuned-help--written-items`: groups and their specs in written order. -/
def writtenItems : List Group → List Item
  | [] => []
  | group :: rest =>
      group.specs.map (fun spec =>
        ⟨group.title, spec.key, spec.description, spec.command⟩) ++
      writtenItems rest

/-- Flattening keeps every item and invents none. -/
theorem writtenItems_length (groups : List Group) :
    (writtenItems groups).length =
      (groups.map (fun group => group.specs.length)).sum := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      simp [writtenItems, ih, List.length_append]

/-- The first group's items all come before the rest: the written order is
preserved, not sorted afterwards. -/
theorem writtenItems_first_group (group : Group) (rest : List Group) :
    writtenItems (group :: rest) =
      group.specs.map (fun spec =>
        ⟨group.title, spec.key, spec.description, spec.command⟩) ++
      writtenItems rest := by
  rfl

/-! ## The automatic list: `tuned-help--collect`

A keymap is a list of bindings in the order `map-keymap` visits them.  A
binding is `some command` when the list may show it, and `none` for anything
else bound: a prefix map, a lambda or a command that only types.  A nil
binding falls through to the next map, so it is not a binding here. -/

abbrev Binding := Int × Option String

/-- The `seen` table: the first entry of each key is kept, listable or not. -/
def firstWins : List Binding → List Binding
  | [] => []
  | x :: xs => x :: (firstWins xs).filter fun y => y.1 != x.1

def listable (reserved : Int → Bool) (b : Binding) : Option (Int × String) :=
  match b.2 with
  | some command =>
      if printable b.1 && !reserved b.1 then some (b.1, command) else none
  | none => none

def byKey (a b : Int × String) : Bool := decide (a.1 ≤ b.1)

def collect (reserved : Int → Bool) (maps : List (List Binding)) :
    List (Int × String) :=
  ((firstWins maps.flatten).filterMap (listable reserved)).mergeSort byKey

/-- What pressing `key` runs: the first binding in any active map. -/
def runs (maps : List (List Binding)) (key : Int) : Option (Option String) :=
  (maps.flatten.find? fun b => b.1 == key).map Prod.snd

theorem mem_firstWins (l : List Binding) (b : Binding) :
    b ∈ firstWins l ↔ l.find? (fun y => y.1 == b.1) = some b := by
  induction l with
  | nil => simp [firstWins]
  | cons x xs ih =>
      by_cases h : x.1 = b.1
      · have hx : (x.1 == b.1) = true := by simp [h]
        simp only [firstWins, List.mem_cons, List.mem_filter, List.find?_cons, hx]
        constructor
        · rintro (rfl | ⟨_, hne⟩)
          · rfl
          · simp [h] at hne
        · intro heq
          exact Or.inl (Option.some.inj heq).symm
      · have hx : (x.1 == b.1) = false := by simp [h]
        simp only [firstWins, List.mem_cons, List.mem_filter, List.find?_cons, hx]
        rw [← ih]
        constructor
        · rintro (rfl | ⟨hm, _⟩)
          · exact absurd rfl h
          · exact hm
        · intro hm
          refine Or.inr ⟨hm, ?_⟩
          simpa using fun e : b.1 = x.1 => h e.symm

theorem listable_eq_some (reserved) (b : Binding) (key : Int) (command : String) :
    listable reserved b = some (key, command) ↔
      b = (key, some command) ∧ printable key = true ∧ reserved key = false := by
  obtain ⟨k, c⟩ := b
  cases c with
  | none => simp [listable]
  | some c =>
      simp only [listable]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        constructor
        · intro e
          injection e with e
          injection e with e1 e2
          subst e1 e2
          exact ⟨rfl, h.1, h.2⟩
        · rintro ⟨e, _, _⟩
          injection e with e1 e2
          injection e2 with e2
          subst e1 e2
          rfl
      · rename_i h
        constructor
        · intro e; simp at e
        · rintro ⟨e, hp, hr⟩
          injection e with e1 _
          subst e1
          exact absurd (by simp [hp, hr]) h

/-- **The list shows exactly what the keys run**: `command` is listed for
`key` when, and only when, pressing `key` runs it and the key may be shown. -/
theorem mem_collect (reserved) (maps) (key : Int) (command : String) :
    (key, command) ∈ collect reserved maps ↔
      runs maps key = some (some command) ∧
        printable key = true ∧ reserved key = false := by
  rw [collect, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, hl⟩
    obtain ⟨rfl, hp, hr⟩ := (listable_eq_some _ _ _ _).mp hl
    rw [mem_firstWins] at hb
    exact ⟨by simp [runs, hb], hp, hr⟩
  · rintro ⟨h, hp, hr⟩
    refine ⟨(key, some command), ?_, (listable_eq_some _ _ _ _).mpr ⟨rfl, hp, hr⟩⟩
    rw [mem_firstWins]
    obtain ⟨b, hb, hs⟩ := Option.map_eq_some_iff.mp h
    have hkey : b.1 = key := by simpa using List.find?_some hb
    rw [hb]
    cases b
    simp_all

theorem firstWins_keys_nodup (l : List Binding) :
    ((firstWins l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [firstWins]
  | cons x xs ih =>
      simp only [firstWins, List.map_cons, List.nodup_cons]
      constructor
      · simp [List.mem_map, List.mem_filter]
      · exact ih.sublist (List.filter_sublist.map Prod.fst)

theorem listed_keys_sublist (reserved) (l : List Binding) :
    ((l.filterMap (listable reserved)).map Prod.fst).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons b rest ih =>
      cases hb : listable reserved b with
      | none => simpa [hb] using ih.cons _
      | some y =>
          obtain ⟨k, c⟩ := y
          have := ((listable_eq_some _ _ _ _).mp hb).1
          subst this
          simpa [hb] using ih.cons_cons k

/-- No key is listed twice. -/
theorem collect_keys_nodup (reserved) (maps) :
    ((collect reserved maps).map Prod.fst).Nodup :=
  ((List.mergeSort_perm _ byKey).map Prod.fst).nodup_iff.mpr
    ((firstWins_keys_nodup _).sublist (listed_keys_sublist _ _))

/-- The keys come out in character order. -/
theorem collect_sorted (reserved) (maps) :
    (collect reserved maps).Pairwise (fun a b => a.1 ≤ b.1) := by
  have sorted := List.pairwise_mergeSort (le := byKey)
    (fun a b c h1 h2 => by simp [byKey] at h1 h2 ⊢; omega)
    (fun a b => by simp [byKey]; omega)
    ((firstWins maps.flatten).filterMap (listable reserved))
  exact sorted.imp fun h => by simpa [byKey] using h

/-- The case that was wrong: the buffer binds `g` to a prefix or a lambda and
a shared map binds it to a command.  Nothing is listed for `g`. -/
theorem a_shadowed_command_is_not_listed :
    collect (fun _ => false) [[(103, none)], [(103, some "shared")]] = [] := by
  have none_listed :
      (firstWins [[(103, none)], [(103, some "shared")]].flatten).filterMap
        (listable fun _ => false) = [] := by decide
  simp only [collect, none_listed, List.mergeSort_nil]

end Tuned.HelpEntries
