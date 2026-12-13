/-
# F5 – F9: one key per tool

Both sets of keys, the author's and `configs/config.el`'s, call
`tuned-panel-toggle-tool`, modelled as `press`.

## Specification

For a tool key, "the tool is showing" means some window of the frame shows it.

* S1 reach: pressing the key runs its command, whatever the Evil state and
  the buffer.
* S2 open: a tool that is not showing is showing afterwards, in the panel on
  its own side.
* S3 hide: a tool that is showing is not showing afterwards.
* S4 keep: a window that is no panel and shows something else stays as it was.

A frame is its list of windows, so a theorem over all lists covers every
window combination; `crowded` says the frame has no room for both side
panels.  S2 to S4 hold for every frame, with no assumption on how it came
about.  The keys that were there before (`oldAuthor`, `oldUser`) are kept
below with the frames where they failed S3.

S1 is about keymaps: `lookup_reaches_global` says what has to be true of them.
That premise is a fact about the running Emacs, which no proof here
establishes; `tests/tuned-function-key-tests.el` enumerates it.  The same file
compares `press` with the running code.
-/

namespace Tuned.FunctionKeys

/-! ## S1: the key reaches its command -/

/-- The keymaps above the global one, highest first: text properties, Evil's
state maps, minor modes, the major mode. -/
def lookup {Key Cmd : Type} (above : List (Key → Option Cmd))
    (global : Key → Option Cmd) (k : Key) : Option Cmd :=
  (above.findSome? (· k)).or (global k)

/-- If no keymap above binds the key, the global command runs: whichever maps
there are, in whatever order. -/
theorem lookup_reaches_global {Key Cmd : Type}
    (above : List (Key → Option Cmd)) (global : Key → Option Cmd) (k : Key)
    (free : ∀ m ∈ above, m k = none) :
    lookup above global k = global k := by
  have h : above.findSome? (· k) = none := by
    induction above with
    | nil => rfl
    | cons m rest ih =>
        simp [free m (by simp),
          ih (fun x hx => free x (by simp [hx]))]
  simp [lookup, h]

/-! ## The frame -/

inductive Tool | shell | files | tags | git
  deriving DecidableEq, Repr

inductive Side | left | bottom | right
  deriving DecidableEq, Repr

structure Win where
  tool : Option Tool     -- `none`: an editing buffer, or the launcher page
  side : Option Side     -- a side window
  panel : Bool           -- has the `tuned-panel` parameter
  max : Bool             -- a panel filling the frame
  deriving DecidableEq, Repr

abbrev Frame := List Win

def shows (t : Tool) (ws : Frame) : Bool := ws.any fun w => w.tool == some t

def isPanel (s : Side) (w : Win) : Bool := w.panel && w.side == some s

/-- The panel on `s` shows `t`. -/
def panelShows (s : Side) (t : Tool) (ws : Frame) : Bool :=
  ws.any fun w => isPanel s w && w.tool == some t

def unmax (ws : Frame) : Frame := ws.map fun w => { w with max := false }

/-- `tuned-panel-show`: the panel on `s` gets the content `c`. -/
def showOn (s : Side) (c : Option Tool) (ws : Frame) : Frame :=
  if ws.any (isPanel s) then
    (unmax ws).map fun w => if isPanel s w then { w with tool := c } else w
  else
    unmax ws ++ [{ tool := c, side := some s, panel := true, max := false }]

/-- `tuned-panel-toggle-side`.  A panel filling the frame is put back, not
hidden.  `tab` is the tool each panel showed last. -/
def toggleSide (tab : Side → Option Tool) (s : Side) (ws : Frame) : Frame :=
  match ws.find? (isPanel s) with
  | some w => if w.max then unmax ws else ws.filter fun w => !isPanel s w
  | none => showOn s (tab s) ws

/-! ## `tuned-panel-toggle-tool` -/

/-- Every window showing `t` goes: a side window is deleted, any other shows
something else and is no panel.  A panel filling the frame goes back first. -/
def hide (t : Tool) (ws : Frame) : Frame :=
  ((unmax ws).filter fun w => !(w.tool == some t && w.side.isSome)).map
    fun w =>
      if w.tool == some t then { w with tool := none, panel := false } else w

/-- The side that competes for the frame's width. -/
def opposite : Side → Option Side
  | .left => some .right
  | .right => some .left
  | .bottom => none

/-- `tuned-panel--make-room`: a panel that has to be made in a crowded frame
first closes the panel of the other side. -/
def room (crowded : Bool) (s : Side) (ws : Frame) : Frame :=
  if crowded && !ws.any (isPanel s) then
    ws.filter fun w => !((opposite s).any fun o => isPanel o w)
  else ws

def press (home : Tool → Side) (crowded : Bool) (t : Tool) (ws : Frame) : Frame :=
  if shows t ws then hide t ws
  else showOn (home t) (some t) (room crowded (home t) ws)

/-! ## S2 and S3, in every frame -/

theorem showOn_shows (s : Side) (t : Tool) (ws : Frame) :
    shows t (showOn s (some t) ws) = true := by
  unfold showOn shows
  split
  · rename_i h
    rw [List.any_eq_true] at h ⊢
    obtain ⟨w, mem, here⟩ := h
    refine ⟨{ w with max := false, tool := some t }, ?_, by simp⟩
    refine List.mem_map.mpr ⟨{ w with max := false }, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨w, mem, rfl⟩
    · have : isPanel s { w with max := false } = true := by
        simpa [isPanel] using here
      simp [this]
  · simp

theorem hide_hides (t : Tool) (ws : Frame) : shows t (hide t ws) = false := by
  unfold shows hide
  rw [List.any_eq_false]
  intro w mem
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
  by_cases h : v.tool = some t <;> simp [h]

theorem press_hides (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) (up : shows t ws = true) :
    shows t (press home crowded t ws) = false := by
  simp [press, up, hide_hides]

theorem press_opens (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) (closed : shows t ws = false) :
    shows t (press home crowded t ws) = true := by
  simp [press, closed, showOn_shows]

/-- **The contract**: in every frame a press flips whether the tool shows. -/
theorem press_toggles (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) : shows t (press home crowded t ws) = !shows t ws := by
  cases up : shows t ws
  · simp [press_opens home crowded t ws up]
  · simp [press_hides home crowded t ws up]

theorem press_twice (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) :
    shows t (press home crowded t (press home crowded t ws)) = shows t ws := by
  simp [press_toggles]

theorem showOn_panelShows (s : Side) (t : Tool) (ws : Frame) :
    panelShows s t (showOn s (some t) ws) = true := by
  unfold showOn panelShows
  split
  · rename_i h
    rw [List.any_eq_true] at h ⊢
    obtain ⟨w, mem, here⟩ := h
    have now : isPanel s { w with max := false } = true := by
      simpa [isPanel] using here
    refine ⟨{ w with max := false, tool := some t }, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨{ w with max := false }, ?_, by simp [now]⟩
      exact List.mem_map.mpr ⟨w, mem, rfl⟩
    · simp [isPanel] at here ⊢
      exact here
  · simp [isPanel]

/-- A tool that opens is in the panel of its own side, crowded or not. -/
theorem press_opens_at_home (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) (closed : shows t ws = false) :
    panelShows (home t) t (press home crowded t ws) = true := by
  simp [press, closed, showOn_panelShows]

/-! ## S4: other windows stay -/

theorem press_keeps (home : Tool → Side) (crowded : Bool) (t : Tool)
    (ws : Frame) (w : Win) (mem : w ∈ ws) (plain : w.panel = false)
    (other : w.tool ≠ some t) :
    { w with max := false } ∈ press home crowded t ws := by
  have un : { w with max := false } ∈ unmax ws :=
    List.mem_map.mpr ⟨w, mem, rfl⟩
  unfold press
  split
  · unfold hide
    refine List.mem_map.mpr ⟨{ w with max := false }, ?_, by simp [other]⟩
    exact List.mem_filter.mpr ⟨un, by simp [other]⟩
  · have kept : w ∈ room crowded (home t) ws := by
      unfold room
      split
      · refine List.mem_filter.mpr ⟨mem, ?_⟩
        cases opposite (home t) <;> simp [isPanel, plain]
      · exact mem
    have un' : { w with max := false } ∈ unmax (room crowded (home t) ws) :=
      List.mem_map.mpr ⟨w, kept, rfl⟩
    unfold showOn
    split
    · refine List.mem_map.mpr ⟨{ w with max := false }, un', ?_⟩
      simp [isPanel, plain]
    · exact List.mem_append_left _ un'

/-! ## What the keys did before

`home t` is `tuned-panel--role-side`: the layout, then the user's moves. -/

def oldAuthor (home : Tool → Side) (tab : Side → Option Tool) (t : Tool)
    (ws : Frame) : Frame :=
  match t with
  | .git =>
      if shows .git ws then toggleSide tab (home .git) ws
      else showOn (home .git) (some .git) ws
  | t =>
      if panelShows (home t) t ws then toggleSide tab (home t) ws
      else if t == .tags && shows .tags ws then
        -- `tuned-tagbar-toggle` closes a tagbar shown anywhere else.
        ws.map fun w => if w.tool == some .tags then { w with tool := none } else w
      else showOn (home t) (some t) ws

def oldUser (home : Tool → Side) (tab : Side → Option Tool) (t : Tool)
    (ws : Frame) : Frame :=
  match ws.find? fun w => w.tool == some t with
  | none => showOn (home t) (some t) ws
  | some w =>
      -- A panel filling the frame has no `window-side`: it is quit too.
      match w.side, w.max with
      | some s, false => toggleSide tab s ws
      | _, _ => ws.replace w { w with tool := none }   -- `quit-window`

/-! ### Where they failed S3 -/

def home : Tool → Side
  | .files | .tags => .left
  | .shell => .bottom
  | .git => .right

def noTab : Side → Option Tool := fun _ => none

def editor : Win := { tool := none, side := none, panel := false, max := false }

/-- The tool in an editing window, as after `C-x b`. -/
def plain (t : Tool) : Win :=
  { tool := some t, side := none, panel := false, max := false }

def inPanel (t : Tool) : Win :=
  { tool := some t, side := some (home t), panel := true, max := false }

/-- F8 with the status in an editing window opens the right panel and leaves
the status where it was. -/
theorem author_git_in_editing_window :
    oldAuthor home noTab .git [editor, plain .git] =
      [editor, plain .git,
       { tool := none, side := some .right, panel := true, max := false }] := by
  decide

/-- F5, F6 with the tool in an editing window open a second view of it. -/
theorem author_shell_in_editing_window :
    shows .shell (oldAuthor home noTab .shell [editor, plain .shell]) = true := by
  decide

theorem author_files_in_editing_window :
    shows .files (oldAuthor home noTab .files [editor, plain .files]) = true := by
  decide

/-- The author's keys put back a panel filling the frame instead of hiding
the tool, for every tool. -/
theorem author_maximized (t : Tool) :
    shows t (oldAuthor home noTab t [{ inPanel t with max := true }]) = true := by
  cases t <;> decide

/-- `my-toggle-tool` does hide it, by quitting the window. -/
theorem user_maximized_hides (t : Tool) :
    shows t (oldUser home noTab t [{ inPanel t with max := true }]) = false := by
  cases t <;> decide

/-- The tool in two windows: `my-toggle-tool` acts on the first only. -/
theorem user_two_views :
    shows .git (oldUser home noTab .git [plain .git, inPanel .git]) = true := by
  decide

/-- A side window that is no panel (the tagbar with `tuned-panel-mode` off):
`my-toggle-tool` toggles the panel of that side, which opens one. -/
theorem user_own_side_window :
    shows .tags (oldUser home noTab .tags
      [editor, { tool := some .tags, side := some .left, panel := false,
                 max := false }]) = true := by
  decide

end Tuned.FunctionKeys
