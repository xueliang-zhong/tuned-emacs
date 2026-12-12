/-
# Where `tuned-dired` opens a file: `tuned-dired--target-window`

```elisp
(or (tuned-windows-reusable-window buffer roles)   ; shows it, or a source window
    (tuned-dired--new-window))                     ; else split, via
                                                   ; `tuned-windows-new-window'
```

A frame is a list of windows, most recently used first.  Every window the
policy can tell apart is a value of `Win`, so a theorem over all lists is a
theorem over every number of windows in every arrangement of modes, side
panels, dedication and size.

`choose` is what the Lisp does, checked against the running code on every
small layout.  `before` is what it did; the proof that failed on it gave
`before_splits_the_whole_frame` and `before_puts_the_file_in_the_panel`.  The first model assumed Emacs refuses to split the root of a frame with
side windows; the layout comparison showed it does not.
-/

namespace Tuned.OpenWindow

/-- What `tuned-windows-buffer-role` says about the buffer a window shows. -/
inductive Role where
  | source
  | preview
  | dired
  | gitStatus
  | tagbar
  | eshell
  | home
  | other
  deriving DecidableEq, Repr

/-- `tuned-windows-respected-roles`. -/
def Role.respected : Role → Bool
  | .dired | .gitStatus | .tagbar | .eshell => true
  | _ => false

structure Win where
  role : Role
  side : Bool        -- a side window: a panel, the tagbar
  dedicated : Bool
  selected : Bool
  shows : Bool       -- already shows the buffer being opened
  splits : Bool      -- big enough to be split
  deriving DecidableEq, Repr

/-- Neither a side window nor dedicated: one of the editing area's. -/
def Win.ordinary (w : Win) : Bool := !w.side && !w.dedicated

inductive Choice where
  | show (w : Win)      -- put the buffer in this window
  | beside (w : Win)    -- split this window, use the new one
  | besideRoot          -- split the whole frame
  deriving DecidableEq, Repr

def sourceRoles : List Role := [.source]

/-- A window that may be reused: ordinary, not the one point is in. -/
def reusable (roles : List Role) (w : Win) : Bool :=
  w.ordinary && !w.selected && roles.contains w.role

/-- A buffer opened from the selected home screen splits. -/
def homeSplits (ws : List Win) : Bool :=
  ws.any fun w => w.selected && w.role == .home

def reuse (roles : List Role) (ws : List Win) : Option Win :=
  (ws.find? (·.shows)).or
    (if homeSplits ws then none else ws.find? (reusable roles))

def isSource (w : Win) : Bool := w.ordinary && w.role == .source

/-- `tuned-windows--split-parent` without its last resort. -/
def sourceParent (ws : List Win) : Option Win :=
  ((ws.find? fun w => w.selected && isSource w).or (ws.find? isSource)).or
    (ws.find? fun w => w.selected && w.ordinary)

/-- Where point is, as a choice: what `(selected-window)` gave. -/
def stay (ws : List Win) : Choice :=
  match ws.find? (·.selected) with
  | some w => .show w
  | none => .besideRoot

/-! ## As it was -/

def before (roles : List Role) (room : Bool) (ws : List Win) : Choice :=
  match reuse roles ws with
  | some w => .show w
  | none =>
    match sourceParent ws with
    | some p => if p.splits then .beside p else stay ws
    | none => if room then .besideRoot else stay ws

/-! ## As it is -/

/-- With no source window and point in a panel, split the editing area. -/
def parent (ws : List Win) : Option Win :=
  (sourceParent ws).or (ws.find? (·.ordinary))

/-- No room to split: take an editing window, not the one point is in and
not a tool's, as far as there is one. -/
def lastResort (ws : List Win) : Option Win :=
  ((ws.find? fun w => w.ordinary && !w.selected && !w.role.respected).or
    (ws.find? fun w => w.ordinary && !w.selected)).or
    (ws.find? (·.ordinary))

def choose (roles : List Role) (room : Bool) (ws : List Win) : Choice :=
  match reuse roles ws with
  | some w => .show w
  | none =>
    match parent ws with
    | some p =>
      if p.splits then .beside p
      else match lastResort ws with
        | some w => .show w
        | none => stay ws
    | none => if room then .besideRoot else stay ws

/-! ## The counterexample -/

/-- The Dired panel of F6, where point is. -/
def diredPanel : Win :=
  { role := .dired, side := true, dedicated := false, selected := true,
    shows := false, splits := true }

/-- The editing window after `emacs -nw .`: it shows Dired, not a file. -/
def diredMain : Win :=
  { role := .dired, side := false, dedicated := false, selected := false,
    shows := false, splits := true }

/-- `emacs -nw .`, then F6. -/
def dirThenF6 : List Win := [diredPanel, diredMain]

/-- **RET on a file then splits the whole frame**: there is no source window
and point's window is a side window, so the parent is the frame's root.  Emacs
allows that split, and the new window lands outside the panels, across the
full height, instead of beside the editing window.  This is the goal "a new
window stays in the editing area" failing on the code as it is. -/
theorem before_splits_the_whole_frame :
    before sourceRoles true dirThenF6 = .besideRoot := by decide

theorem corrected_splits_the_editing_window :
    choose sourceRoles true dirThenF6 = .beside diredMain := by decide

/-- The same frame with no room left to split. -/
def crowdedPanel : Win := { diredPanel with splits := false }
def crowdedMain : Win := { diredMain with splits := false }

/-- **With no room, RET on a file replaces the panel's listing**, although an
editing window is right there. -/
theorem before_puts_the_file_in_the_panel :
    before sourceRoles false [crowdedPanel, crowdedMain] =
      .show crowdedPanel := by decide

theorem corrected_reuses_the_editing_window :
    choose sourceRoles false [crowdedPanel, crowdedMain] =
      .show crowdedMain := by decide

/-! ## What holds for every frame -/

theorem reusable_ordinary {roles : List Role} {w : Win}
    (h : reusable roles w = true) : w.ordinary = true := by
  simp only [reusable, Bool.and_eq_true] at h
  exact h.1.1

theorem isSource_ordinary {w : Win} (h : isSource w = true) :
    w.ordinary = true := by
  simp only [isSource, Bool.and_eq_true] at h
  exact h.1

theorem sourceParent_ordinary {ws : List Win} {p : Win}
    (h : sourceParent ws = some p) : p.ordinary = true := by
  simp only [sourceParent, Option.or_eq_some_iff] at h
  rcases h with (h | ⟨_, h⟩) | ⟨_, h⟩
  · have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    exact isSource_ordinary this.2
  · exact isSource_ordinary (List.find?_some h)
  · have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    exact this.2

theorem parent_ordinary {ws : List Win} {p : Win} (h : parent ws = some p) :
    p.ordinary = true := by
  simp only [parent, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact sourceParent_ordinary h
  · exact List.find?_some h (p := fun w : Win => w.ordinary)

theorem lastResort_ordinary {ws : List Win} {w : Win}
    (h : lastResort ws = some w) : w.ordinary = true := by
  simp only [lastResort, Option.or_eq_some_iff] at h
  rcases h with (h | ⟨_, h⟩) | ⟨_, h⟩
  · have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  · have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    exact this.1
  · exact List.find?_some h (p := fun w : Win => w.ordinary)

theorem parent_exists {ws : List Win} {w : Win} (mem : w ∈ ws)
    (ord : w.ordinary = true) : parent ws ≠ none := by
  intro h
  simp only [parent, Option.or_eq_none_iff, List.find?_eq_none] at h
  exact h.2 w mem ord

theorem lastResort_exists {ws : List Win} {w : Win} (mem : w ∈ ws)
    (ord : w.ordinary = true) : lastResort ws ≠ none := by
  intro h
  simp only [lastResort, Option.or_eq_none_iff, List.find?_eq_none] at h
  exact h.2 w mem ord

theorem reuse_of_none_shows {roles : List Role} {ws : List Win} {w : Win}
    (none_shows : ∀ x ∈ ws, x.shows = false) (h : reuse roles ws = some w) :
    w ∈ ws ∧ reusable roles w = true := by
  simp only [reuse, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · have hs := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    rw [none_shows w hm] at hs
    cases hs
  · split at h
    · cases h
    · exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- **The file stays in the editing area.**  As long as the frame has an
editing window at all, a file that is not on screen yet goes into an editing
window or beside one: never into a panel or a dedicated window, and never by
splitting the whole frame, whatever else is on it. -/
theorem never_into_a_panel (roles : List Role) (room : Bool) (ws : List Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (editing : ∃ w ∈ ws, w.ordinary = true) :
    (∃ w, w.ordinary = true ∧ choose roles room ws = .show w) ∨
      (∃ p, p.ordinary = true ∧ choose roles room ws = .beside p) := by
  obtain ⟨e, mem, ord⟩ := editing
  unfold choose
  cases hr : reuse roles ws with
  | some w =>
    exact Or.inl ⟨w,
      reusable_ordinary (reuse_of_none_shows none_shows hr).2, rfl⟩
  | none =>
    cases hp : parent ws with
    | none => exact absurd hp (parent_exists mem ord)
    | some p =>
      cases hs : p.splits with
      | true => exact Or.inr ⟨p, parent_ordinary hp, by simp [hs]⟩
      | false =>
        cases hl : lastResort ws with
        | none => exact absurd hl (lastResort_exists mem ord)
        | some w =>
          exact Or.inl ⟨w, lastResort_ordinary hl, by simp [hs]⟩

/-- **The window point is in keeps its buffer** when the frame has another
editing window: the listing you are looking at does not vanish. -/
theorem point_keeps_its_window (roles : List Role) (room : Bool)
    (ws : List Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (other : ∃ w ∈ ws, w.ordinary = true ∧ w.selected = false)
    {t : Win} (h : choose roles room ws = .show t) : t.selected = false := by
  obtain ⟨e, mem, ord, unsel⟩ := other
  unfold choose at h
  cases hr : reuse roles ws with
  | some w =>
    simp only [hr, Choice.show.injEq] at h
    have := (reuse_of_none_shows none_shows hr).2
    simp only [reusable, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact h ▸ this.1.2
  | none =>
    simp only [hr] at h
    cases hp : parent ws with
    | none => exact absurd hp (parent_exists mem ord)
    | some p =>
      simp only [hp] at h
      cases hs : p.splits with
      | true => simp [hs] at h
      | false =>
        cases hl : lastResort ws with
        | none => exact absurd hl (lastResort_exists mem ord)
        | some w =>
          simp only [hs, hl, Bool.false_eq_true, ↓reduceIte,
            Choice.show.injEq] at h
          subst h
          simp only [lastResort, Option.or_eq_some_iff] at hl
          rcases hl with (hl | ⟨_, hl⟩) | ⟨none2, _⟩
          · have := List.find?_some hl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1.2
          · have := List.find?_some hl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.2
          · rw [Option.or_eq_none_iff, List.find?_eq_none,
              List.find?_eq_none] at none2
            exact absurd (by simp [ord, unsel]) (none2.2 e mem)

/-- **A tool's window is overwritten only when there is nothing else**: if
the file replaced a Dired, Git status, tagbar or eshell window, no editing
window could be split and no other editing window was free of tools. -/
theorem tools_keep_their_windows (roles : List Role) (room : Bool)
    (ws : List Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (roles_plain : ∀ r ∈ roles, r.respected = false)
    {t : Win} (h : choose roles room ws = .show t)
    (tool : t.role.respected = true)
    (editing : ∃ w ∈ ws, w.ordinary = true) :
    (∀ p, parent ws = some p → p.splits = false) ∧
      ∀ w ∈ ws, w.ordinary = true → w.selected = false →
        w.role.respected = true := by
  obtain ⟨e, mem, ord⟩ := editing
  unfold choose at h
  cases hr : reuse roles ws with
  | some w =>
    simp only [hr, Choice.show.injEq] at h
    have := (reuse_of_none_shows none_shows hr).2
    simp only [reusable, Bool.and_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at this
    rw [h] at this
    rw [roles_plain t.role this.2] at tool
    cases tool
  | none =>
    simp only [hr] at h
    cases hp : parent ws with
    | none => exact absurd hp (parent_exists mem ord)
    | some p =>
      simp only [hp] at h
      cases hs : p.splits with
      | true => simp [hs] at h
      | false =>
        refine ⟨fun q hq => by simp at hq; exact hq ▸ hs, ?_⟩
        intro w wmem word wsel
        cases hl : lastResort ws with
        | none => exact absurd hl (lastResort_exists mem ord)
        | some x =>
          simp only [hs, hl, Bool.false_eq_true, ↓reduceIte,
            Choice.show.injEq] at h
          subst h
          cases hw : w.role.respected with
          | true => rfl
          | false =>
            simp only [lastResort, Option.or_eq_some_iff] at hl
            rcases hl with (hl | ⟨none1, _⟩) | ⟨none2, _⟩
            · have := List.find?_some hl
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
              rw [this.2] at tool
              cases tool
            · rw [List.find?_eq_none] at none1
              exact absurd (by simp [word, wsel, hw]) (none1 w wmem)
            · rw [Option.or_eq_none_iff, List.find?_eq_none] at none2
              exact absurd (by simp [word, wsel, hw]) (none2.1 w wmem)

end Tuned.OpenWindow
