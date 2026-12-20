/-
# `tuned-tagbar--render`: redraw only when the text would change

A refresh reads the tags of the source buffer.  When their names, levels, faces and
sections are those of the last draw, the tagbar keeps its text and only moves
the positions its tags point at (`tuned-tagbar--move-items`); otherwise it
draws again.  The property: whatever refreshes came before, the tagbar ends as
a full draw of the latest tags would leave it.

The drawn text is modelled by what it is drawn from (`Key`, the value of
`tuned-tagbar--signature-of`).  That the Lisp draw uses nothing else is what
the differential test checks, by comparing the tagbar with a fresh draw.
-/

namespace Tuned.TagbarRefresh

/-- A tag: `label` is its name, face and section, `pos` where it is. -/
structure Tag where
  label : String
  pos : Nat
deriving DecidableEq, Repr

/-- What one refresh reads: the source and icon choice, and the tags. -/
structure Input where
  context : String
  tags : List Tag
deriving DecidableEq, Repr

abbrev Key := String × List String

def Input.key (i : Input) : Key := (i.context, i.tags.map Tag.label)

def Input.positions (i : Input) : List Nat := i.tags.map Tag.pos

structure State where
  drawn : Option Key
  positions : List Nat
deriving DecidableEq, Repr

def start : State := ⟨none, []⟩

/-- `tuned-tagbar--move-items`: the `cl-loop` walks both lists together. -/
def move : List Nat → List Nat → List Nat
  | [], _ => []
  | old, [] => old
  | _ :: old, new :: rest => new :: move old rest

/-- One refresh; the flag says whether the text was drawn again. -/
def step (s : State) (i : Input) : State × Bool :=
  if s.drawn = some i.key then
    (⟨s.drawn, move s.positions i.positions⟩, false)
  else
    (⟨some i.key, i.positions⟩, true)

/-- What a full draw of `i` leaves. -/
def fresh (i : Input) : State := ⟨some i.key, i.positions⟩

/-- A drawn key has as many positions as labels. -/
def Consistent (s : State) : Prop :=
  ∀ k, s.drawn = some k → s.positions.length = k.2.length

theorem move_eq (old new : List Nat) (h : old.length = new.length) :
    move old new = new := by
  induction old generalizing new with
  | nil => cases new <;> simp_all [move]
  | cons a old ih =>
      cases new with
      | nil => simp at h
      | cons b rest => simp [move, ih rest (by simpa using h)]

theorem consistent_start : Consistent start := by
  intro k h
  simp [start] at h

theorem consistent_fresh (i : Input) : Consistent (fresh i) := by
  intro k h
  simp [fresh] at h
  subst h
  simp [fresh, Input.key, Input.positions]

/-- **A refresh leaves what a full draw would.** -/
theorem step_is_fresh (s : State) (i : Input) (h : Consistent s) :
    (step s i).1 = fresh i := by
  unfold step fresh
  split
  · rename_i same
    have len : s.positions.length = i.positions.length := by
      rw [h _ same]
      simp [Input.key, Input.positions]
    simp [same, move_eq _ _ len]
  · rfl

def run (s : State) (inputs : List Input) : State :=
  inputs.foldl (fun s i => (step s i).1) s

theorem consistent_run (s : State) (h : Consistent s) (inputs : List Input) :
    Consistent (run s inputs) := by
  induction inputs generalizing s with
  | nil => simpa [run] using h
  | cons i rest ih =>
      simp only [run, List.foldl_cons]
      exact ih _ (step_is_fresh s i h ▸ consistent_fresh i)

/-- **After any history, the latest refresh decides the tagbar.** -/
theorem run_ends_fresh (history : List Input) (last : Input) :
    run start (history ++ [last]) = fresh last := by
  have h := consistent_run start consistent_start history
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact step_is_fresh _ _ h

/-- The text is drawn again exactly when its key changed. -/
theorem redraws_iff_changed (s : State) (i : Input) :
    (step s i).2 = true ↔ s.drawn ≠ some i.key := by
  unfold step
  split <;> simp_all

/-!
## `tuned-tagbar--indexed-items`: when the source is read again

imenu keeps the first index it made (unless `imenu-auto-rescan` is set), so the
tagbar keeps its own: it reads the source again when asked to (`g`), or when
the text changed and the buffer is small or saved.
-/

/-- The source as one refresh finds it; `text` stands for the tick. -/
structure Source where
  text : Nat
  large : Bool
  modified : Bool
  asked : Bool
deriving DecidableEq, Repr

/-- The text the kept index was read from, if there is one. -/
abbrev Cache := Option Nat

def due (c : Cache) (s : Source) : Bool :=
  s.asked || c.isNone || (c != some s.text && (!s.large || !s.modified))

def read (c : Cache) (s : Source) : Cache :=
  if due c s then some s.text else c

/-- **A small or saved buffer is never shown an old index.** -/
theorem read_current (c : Cache) (s : Source)
    (h : s.large = false ∨ s.modified = false) : read c s = some s.text := by
  unfold read
  split
  · rfl
  · rename_i kept
    unfold due at kept
    rcases h with h | h <;> cases c <;> simp_all

/-- **`g` reads the source again, whatever its size.** -/
theorem read_asked (c : Cache) (s : Source) (h : s.asked = true) :
    read c s = some s.text := by
  simp [read, due, h]

/-- **A large buffer being edited is not scanned.** -/
theorem large_edit_not_scanned (old : Nat) (s : Source) (hl : s.large = true)
    (hm : s.modified = true) (ha : s.asked = false) :
    read (some old) s = some old := by
  simp [read, due, hl, hm, ha]

end Tuned.TagbarRefresh
