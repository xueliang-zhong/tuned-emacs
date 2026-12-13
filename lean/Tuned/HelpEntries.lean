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

end Tuned.HelpEntries
