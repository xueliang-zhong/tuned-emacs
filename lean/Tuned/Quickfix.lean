/-
# `tuned-quickfix`: one list, one window, `]q` from anywhere

Three decisions of the module:

* `open'` / `close'`: `tuned-quickfix-open` and `tuned-quickfix-close`, checked
  against the running code.  `open` / `close` are what they did; the goals that
  failed on those are kept below with their counterexamples;
* `nameOf` / `readBack`: the buffer name the search is quoted in, and the
  greedy `"\\(.*\\)"` swiper reads it back with;
* `errorBuffer`: the buffer `next-error` steps through when
  `tuned-quickfix-next` binds `next-error-last-buffer` to the list.

A frame is its list of windows, `get-buffer-window`'s order first.  Every
window the two commands can tell apart is a `Win`, so a theorem over all
lists covers any number of windows.  `panel` is `tuned-panel-mode`.
-/

namespace Tuned.Quickfix

structure Win where
  qf : Bool       -- shows the quickfix buffer
  side : Bool     -- a side window (the bottom slot)
  panel : Bool    -- a panel window: the `tuned-panel` parameter
  deriving DecidableEq, Repr

abbrev Frame := List Win

def visible (ws : Frame) : Bool := ws.any (·.qf)

def shown (ws : Frame) : Nat := ws.countP (·.qf)

/-- The windows of the editing area. -/
def editing (ws : Frame) : Nat := ws.countP (!·.side)

/-! ## `:copen` -/

/-- The window the list goes to when there is one: the panel's window with
the panel on, even when it fills the frame, else the bottom side window. -/
def slot (panel : Bool) (w : Win) : Bool := if panel then w.panel else w.side

def «open» (panel : Bool) (ws : Frame) : Frame :=
  if ws.any (slot panel) then
    ws.map fun w => if slot panel w then { w with qf := true } else w
  else
    ws ++ [{ qf := true, side := true, panel := panel }]

/-! ## `:cclose` -/

inductive Closed where
  | ok (ws : Frame)
  | error            -- `delete-window` signals: the sole editing window
  deriving DecidableEq, Repr

/-- `tabs` says the panel has another tab to show in the list's place. -/
def close (panel tabs : Bool) (ws : Frame) : Closed :=
  match ws.find? (·.qf) with
  | none => .ok ws
  | some w =>
    if panel && w.panel then
      if tabs then .ok (ws.replace w { w with qf := false })
      else if w.side then .ok (ws.erase w)
      else .ok ws
    else if !w.side && editing ws == 1 then .error
    else .ok (ws.erase w)

/-! ## What held before -/

/-- `:copen` always leaves the list on screen. -/
theorem open_shows (panel : Bool) (ws : Frame) :
    visible («open» panel ws) = true := by
  unfold «open» visible
  split
  · rename_i h
    rw [List.any_eq_true] at h ⊢
    obtain ⟨w, mem, here⟩ := h
    exact ⟨{ w with qf := true }, List.mem_map.mpr ⟨w, mem, by simp [here]⟩, rfl⟩
  · simp

/-- With no list on screen, `:cclose` changes nothing. -/
theorem close_without_window (panel tabs : Bool) (ws : Frame)
    (h : visible ws = false) : close panel tabs ws = .ok ws := by
  have : ws.find? (·.qf) = none := by
    rw [List.find?_eq_none]
    intro x hx hq
    have : ws.any (·.qf) = true := List.any_eq_true.mpr ⟨x, hx, hq⟩
    rw [visible] at h
    rw [h] at this
    cases this
  simp [close, this]

/-- **The ordinary round trip**: with no side window and no list shown,
`:copen` then `:cclose` gives the frame back. -/
theorem open_then_close (ws : Frame) (hide : visible ws = false)
    (noSide : ws.any (·.side) = false) :
    close false false («open» false ws) = .ok ws := by
  have opened : «open» false ws = ws ++ [⟨true, true, false⟩] := by
    have : ws.any (slot false) = false := by
      have : slot false = (·.side) := by
        funext w
        simp [slot]
      rw [this]
      exact noSide
    simp [«open», this]
  have none : ws.find? (·.qf) = .none := by
    rw [List.find?_eq_none]
    intro x hx hq
    have : ws.any (·.qf) = true := List.any_eq_true.mpr ⟨x, hx, hq⟩
    rw [visible] at hide
    rw [hide] at this
    cases this
  have notin : (⟨true, true, false⟩ : Win) ∉ ws := by
    intro h
    rw [List.find?_eq_none] at none
    exact none _ h rfl
  rw [opened]
  unfold close
  rw [List.find?_append, none]
  simp [List.erase_append, notin]

/-! ## Where it fell short

Goals: `:cclose` never signals; after it the list is off screen; `:copen`
leaves exactly one window showing the list. -/

/-- The list alone in the frame, as after `SPC w m` or `:b *quickfix*`. -/
def alone : Frame := [⟨true, false, false⟩]

/-- **`:cclose` signals an error** instead of closing. -/
theorem close_signals_when_alone : close false false alone = .error := by
  decide

/-- The list in an editing window, which has another window beside it. -/
def inAnEditingWindow : Frame := [⟨true, false, false⟩, ⟨false, false, false⟩]

/-- **`:copen` makes a second window of the list.** -/
theorem open_shows_it_twice :
    shown («open» false inAnEditingWindow) = 2 := by decide

/-- **`:cclose` then leaves it on screen.** -/
theorem close_leaves_it_visible :
    close false false [⟨true, false, false⟩, ⟨false, false, false⟩,
        ⟨true, true, false⟩] =
      .ok [⟨false, false, false⟩, ⟨true, true, false⟩] := by decide

/-- The panel maximized with `SPC w m`: its window is no side window, and the
list is its only tab. -/
def maximized : Frame := [⟨true, false, true⟩]

/-- **`:cclose` does nothing, and says nothing.**  Reachable with the panel on. -/
theorem close_does_nothing_when_maximized :
    close true false maximized = .ok maximized := by decide

/-! ## As it is

`:copen` goes to the window already showing the list.  `:cclose` removes the
list from every window: a panel with another tab shows that one; when every
editing window showed the list, one of them goes back to its previous buffer;
and a panel maximized on the list first goes back to its side, so the frame
is as before `SPC w m`.

Removing every view was the first design: its proof did not go through. -/

def open' (panel : Bool) (ws : Frame) : Frame :=
  if visible ws then ws else «open» panel ws

/-- A panel filling the frame: no longer a side window. -/
def fills (w : Win) : Bool := w.panel && !w.side

/-- Maximized on the list: the editing window comes back with its previous
buffer, and the panel goes back to its side, still on the list. -/
def restore (ws : Frame) : Frame :=
  if ws.any (fun w => w.qf && fills w) then
    (ws.map fun w => if fills w then ⟨false, false, false⟩ else w) ++
      [⟨true, true, true⟩]
  else ws

/-- What is left of one window: itself, its panel's other tab, or nothing. -/
def leave (panel tabs : Bool) (w : Win) : Option Win :=
  if !w.qf then some w
  else if panel && w.panel && tabs then some { w with qf := false }
  else none

def drop (panel tabs : Bool) (ws : Frame) : Frame :=
  let kept := ws.filterMap (leave panel tabs)
  if kept.any (!·.side) then kept
  else match ws.find? (!·.side) with
    | some w => { w with qf := false } :: kept
    | none => kept

def close' (panel tabs : Bool) (ws : Frame) : Frame :=
  drop panel tabs (if panel then restore ws else ws)

theorem leave_hides {panel tabs : Bool} {w v : Win}
    (h : leave panel tabs w = some v) : v.qf = false := by
  unfold leave at h
  split at h
  · rename_i q
    injection h with h
    subst h
    simpa using q
  · split at h
    · injection h with h
      subst h
      rfl
    · cases h

theorem drop_hides (panel tabs : Bool) (ws : Frame) :
    visible (drop panel tabs ws) = false := by
  have kept : (ws.filterMap (leave panel tabs)).any (·.qf) = false := by
    rw [List.any_eq_false]
    intro v hv
    obtain ⟨w, _, h⟩ := List.mem_filterMap.mp hv
    simp [leave_hides h]
  unfold visible drop
  simp only
  split
  · exact kept
  · split
    · simp only [List.any_cons, kept, Bool.or_self]
    · exact kept

/-- **The list is off the screen after `:cclose`**, and `:cclose` cannot
signal: it is a function of the frame. -/
theorem close'_hides (panel tabs : Bool) (ws : Frame) :
    visible (close' panel tabs ws) = false :=
  drop_hides panel tabs _

theorem drop_keeps_editing (panel tabs : Bool) (ws : Frame)
    (h : ∃ w ∈ ws, w.side = false) :
    ∃ w ∈ drop panel tabs ws, w.side = false := by
  unfold drop
  simp only
  split
  · rename_i left
    obtain ⟨w, mem, side⟩ := List.any_eq_true.mp left
    exact ⟨w, mem, by simpa using side⟩
  · split
    · rename_i w found
      have := List.find?_some found
      exact ⟨{ w with qf := false }, List.mem_cons_self .., by simpa using this⟩
    · rename_i none
      obtain ⟨w, mem, side⟩ := h
      rw [List.find?_eq_none] at none
      exact absurd (by simp [side]) (none w mem)

theorem restore_keeps_editing (ws : Frame) (h : ∃ w ∈ ws, w.side = false) :
    ∃ w ∈ restore ws, w.side = false := by
  obtain ⟨w, mem, side⟩ := h
  unfold restore
  split
  · refine ⟨if fills w then ⟨false, false, false⟩ else w,
      List.mem_append_left _ (List.mem_map.mpr ⟨w, mem, rfl⟩), ?_⟩
    split
    · rfl
    · exact side
  · exact ⟨w, mem, side⟩

/-- **An editing window is left, whatever showed the list.** -/
theorem close'_keeps_editing (panel tabs : Bool) (ws : Frame)
    (h : ∃ w ∈ ws, w.side = false) :
    ∃ w ∈ close' panel tabs ws, w.side = false := by
  unfold close'
  apply drop_keeps_editing
  split
  · exact restore_keeps_editing ws h
  · exact h

/-- **Maximized on the list, `:cclose` gives the editing window back.** -/
theorem close'_unmaximizes :
    close' true false maximized = [⟨false, false, false⟩] := by decide

/-- With another tab, the panel comes back to its side showing it. -/
theorem close'_unmaximizes_to_the_next_tab :
    close' true true maximized =
      [⟨false, false, false⟩, ⟨false, true, true⟩] := by decide

/-- The three frames the code failed on are handled. -/
theorem close'_alone : close' false false alone = [⟨false, false, false⟩] := by
  decide

theorem open'_no_second_view :
    shown (open' false inAnEditingWindow) = 1 := by decide

theorem open'_one_window (panel : Bool) (ws : Frame) (h : shown ws ≤ 1)
    (oneSlot : ws.countP (slot panel) ≤ 1) : shown (open' panel ws) = 1 := by
  unfold open'
  split
  · rename_i vis
    have : 0 < shown ws := by
      unfold shown visible at *
      rw [List.countP_pos_iff]
      exact List.any_eq_true.mp vis
    omega
  · rename_i vis
    have zero : ∀ w ∈ ws, w.qf = false := by
      intro w hw
      cases hq : w.qf
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨w, hw, hq⟩) vis
    unfold «open» shown
    split
    · rename_i here
      have eq : (ws.map fun w =>
            if slot panel w then { w with qf := true } else w).countP (·.qf) =
          ws.countP (slot panel) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro w hw
        cases hs : slot panel w <;> simp [Function.comp, hs, zero w hw]
      rw [eq]
      have : 0 < ws.countP (slot panel) := by
        rw [List.countP_pos_iff]
        exact List.any_eq_true.mp here
      omega
    · have none : ws.countP (·.qf) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        simp [zero w hw]
      simp [List.countP_append, none]

/-! ## The name carries the search

swiper reads the search back with a greedy `"\\(.*\\)"`: from the first
quote to the last one. -/

def nameOf (search : List Char) : List Char :=
  "*quickfix \"".toList ++ search ++ "\"*".toList

/-- `.` does not cross a line, so a name holding a newline does not match.
Else: from the first quote to the last one. -/
def readBack (name : List Char) : Option (List Char) :=
  if '\n' ∈ name then none
  else some ((((name.dropWhile (· != '"')).drop 1).reverse.dropWhile
    (· != '"')).drop 1).reverse

/-- **Any one-line search is read back**, quotes included, and with a `<2>`
behind the name. -/
theorem search_round_trips (search suffix : List Char)
    (noQuote : '"' ∉ suffix) (oneLine : '\n' ∉ search)
    (plain : '\n' ∉ suffix) :
    readBack (nameOf search ++ suffix) = some search := by
  have noNewline : '\n' ∉ nameOf search ++ suffix := by
    have a : "*quickfix \"".toList = ['*','q','u','i','c','k','f','i','x',' ','"'] := by
      decide
    have b : "\"*".toList = ['"','*'] := by decide
    simp [nameOf, a, b, oneLine, plain]
  have front : (nameOf search ++ suffix).dropWhile (· != '"') =
      '"' :: (search ++ '"' :: '*' :: suffix) := by
    have : "*quickfix \"".toList = ['*','q','u','i','c','k','f','i','x',' ','"'] := by
      decide
    have star : "\"*".toList = ['"','*'] := by decide
    simp [nameOf, this, star, List.dropWhile]
  have back : (search ++ '"' :: '*' :: suffix).reverse.dropWhile (· != '"') =
      '"' :: search.reverse := by
    have : (search ++ '"' :: '*' :: suffix).reverse =
        (suffix.reverse ++ ['*']) ++ '"' :: search.reverse := by
      simp
    rw [this]
    rw [List.dropWhile_append_of_pos]
    · simp [List.dropWhile]
    · intro c hc
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hc
      rcases hc with h | rfl
      · simp only [bne_iff_ne, ne_eq]
        intro e
        exact noQuote (e ▸ h)
      · decide
  unfold readBack
  rw [ite_eq_right noNewline, front]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [back]
  simp

/-- A search over two lines is not read back. -/
theorem two_lines_are_not_read_back :
    readBack (nameOf ['a', '\n', 'b']) = none := by decide

/-! ## `]q` steps through the list from any buffer

`next-error-find-buffer`: the user's own function, then
`next-error-last-buffer`, then the current buffer, then any. -/

def errorBuffer {α : Type} (custom last current : Option α) (any : Option α) :
    Option α :=
  custom.or (last.or (current.or any))

/-- **With `next-error-find-buffer-function` left at `ignore`, the list wins**,
whatever buffer is current and whatever other error buffers there are. -/
theorem the_list_is_stepped {α : Type} (list : α) (current any : Option α) :
    errorBuffer none (some list) current any = some list := rfl

end Tuned.Quickfix
