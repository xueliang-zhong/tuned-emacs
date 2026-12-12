/-
# `tuned-modeline.el`: the pure parts of the mode line

* `tuned-modeline--parse-head` — the branch a `HEAD` line names;
* `tuned-modeline--text` — `%` kept literal in a mode line string;
* `tuned-modeline--type-name` — the file type from the major mode's name;
* `tuned-modeline--branch-section`, `--file-info` — what a window of a given
  width shows;
* `tuned-modeline--state` — the block of an Evil state;
* `tuned-modeline--adopt` with `tuned-spinner-mode-line-install` — which
  buffer draws the loader slot as the mode goes on and off;
* `tuned-modeline--render` — the mode line list that holds the right part;
* `tuned-modeline--blend` — one colour channel between two colours.
-/

namespace Tuned.Modeline

/-! ## The branch -/

def refPrefix : List Char := "ref: refs/heads/".toList

def parseHead (head : List Char) : Option (List Char) :=
  if refPrefix.isPrefixOf head then some (head.drop refPrefix.length)
  else if 7 ≤ head.length then some (head.take 7)
  else none

/-- **Round trip**: the line Git writes for a branch gives that branch back,
whatever its name (slashes included). -/
theorem parse_ref (branch : List Char) :
    parseHead (refPrefix ++ branch) = some branch := by
  have h : refPrefix.isPrefixOf (refPrefix ++ branch) = true := by
    rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append _ _
  simp [parseHead, h]

/-- A detached head is shown as exactly its first seven characters. -/
theorem parse_detached (head : List Char)
    (href : refPrefix.isPrefixOf head = false) (hlen : 7 ≤ head.length) :
    parseHead head = some (head.take 7) ∧ (head.take 7).length = 7 := by
  refine ⟨by simp [parseHead, href, hlen], ?_⟩
  simp; omega

/-! ## `%` in mode line strings -/

def escape : List Char → List Char
  | [] => []
  | c :: rest =>
      if c = '%' then '%' :: '%' :: escape rest else c :: escape rest

/-- What the mode line draws for a string: `%%` is one `%`.  Any other `%`
is a directive, which `none` stands for. -/
def display : List Char → Option (List Char)
  | [] => some []
  | '%' :: '%' :: rest => (display rest).map ('%' :: ·)
  | '%' :: _ => none
  | c :: rest => (display rest).map (c :: ·)

/-- **A name is drawn as it is**: no character of it is read as a directive. -/
theorem escape_is_drawn_literally (s : List Char) :
    display (escape s) = some s := by
  induction s with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : c = '%'
    · subst h; simp [escape, display, ih]
    · simp [escape, h, display, ih]

/-! ## The file type -/

def tsSuffix : List Char := "-ts-mode".toList
def modeSuffix : List Char := "-mode".toList

def dropEnd (s : List Char) (n : Nat) : List Char := s.take (s.length - n)

def typeName (name : List Char) : List Char :=
  if tsSuffix.isSuffixOf name then dropEnd name tsSuffix.length
  else if modeSuffix.isSuffixOf name then dropEnd name modeSuffix.length
  else name

/-- A tree-sitter mode is named like its classic mode. -/
theorem typeName_ts (base : List Char) : typeName (base ++ tsSuffix) = base := by
  have h : tsSuffix.isSuffixOf (base ++ tsSuffix) = true := by
    rw [List.isSuffixOf_iff_suffix]; exact List.suffix_append _ _
  simp [typeName, h, dropEnd]

/-! ## Width -/

/-- Columns of the branch in a window of `width`; 0 hides it. -/
def branchRoom (width : Nat) : Nat :=
  if width < 50 then 0 else if width < 100 then 16 else 32

def showsEncoding (width : Nat) : Bool := 80 ≤ width
def showsType (width : Nat) : Bool := 60 ≤ width

/-- `truncate-string-to-width` with an ellipsis: a long branch keeps one
column less than its room, for the `…`. -/
def cut (room : Nat) (branch : List Char) : List Char :=
  if branch.length ≤ room then branch else branch.take (room - 1) ++ ['…']

def branchSection (width : Nat) (branch : List Char) : List Char :=
  if branchRoom width = 0 then []
  else ' ' :: escape (cut (branchRoom width) branch) ++ [' ']

/-- **Widening a window never takes anything away**: the branch gets no
shorter, and neither the encoding nor the type disappears. -/
theorem wider_shows_no_less {a b : Nat} (h : a ≤ b) :
    branchRoom a ≤ branchRoom b ∧
      (showsEncoding a = true → showsEncoding b = true) ∧
      (showsType a = true → showsType b = true) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold branchRoom
    split <;> split <;> (try split) <;> (try split) <;> omega
  · simp [showsEncoding]; omega
  · simp [showsType]; omega

/-- A shown branch never takes more than its room, and one that fits is
shown whole. -/
theorem branch_fits (room : Nat) (branch : List Char) (h : 0 < room) :
    (cut room branch).length ≤ room ∧
      (branch.length ≤ room → cut room branch = branch) := by
  unfold cut
  split
  · exact ⟨by assumption, fun _ => rfl⟩
  · exact ⟨by simp; omega, fun h' => absurd h' (by assumption)⟩

/-! ## The state block -/

inductive Kind | normal | insert | visual | replace | other
  deriving DecidableEq

inductive Evil | off | normal | insert | visual | replace | operator | motion | emacs
  deriving DecidableEq

inductive Selection | char | line | block
  deriving DecidableEq

def state : Evil → Selection → Kind × String
  | .normal, _ => (.normal, "NORMAL")
  | .insert, _ => (.insert, "INSERT")
  | .visual, .line => (.visual, "V-LINE")
  | .visual, .block => (.visual, "V-BLOCK")
  | .visual, .char => (.visual, "VISUAL")
  | .replace, _ => (.replace, "REPLACE")
  | .operator, _ => (.other, "O-PENDING")
  | .motion, _ => (.other, "MOTION")
  | _, _ => (.other, "EMACS")

/-- The block is never blank, and only the normal state looks normal. -/
theorem state_is_told_apart (e : Evil) (s : Selection) :
    (state e s).2 ≠ "" ∧ ((state e s).1 = .normal ↔ e = .normal) := by
  cases e <;> cases s <;> decide

/-! ## The loader slot -/

/-- What a mode line is made of: the default before the mode, the mode's own
format (which draws the slot), or a buffer's private one. -/
inductive Base | old | native | own
  deriving DecidableEq

structure Line where
  on : Bool
  /-- `none` follows the default; `(true, b)` is `b` behind a slot. -/
  loc : Option (Bool × Base)
  busy : Bool
  deriving DecidableEq

def default (on : Bool) : Base := if on then .native else .old

def shown (l : Line) : Bool × Base := l.loc.getD (false, default l.on)

def slots (l : Line) : Nat :=
  (if (shown l).1 then 1 else 0) + (if (shown l).2 = .native then 1 else 0)

/-- `tuned-spinner-mode-line-install`. -/
def install (l : Line) : Line :=
  if (shown l).1 || (l.on && (shown l).2 == .native) then l
  else { l with loc := some (true, (shown l).2) }

/-- A buffer's copy of the old default is dropped; a wrapped one is wrapped
again when the new default draws no slot. -/
def drop (on : Bool) (l : Line) : Line :=
  if l.loc = some (false, default l.on) then { l with on := on, loc := none }
  else if l.loc = some (true, default l.on) then
    let l' := { l with on := on, loc := none }
    if on then l' else install l'
  else { l with on := on }

/-- `tuned-modeline--adopt`, for one buffer. -/
def adopt (on : Bool) (l : Line) : Line :=
  if (drop on l).busy then install (drop on l) else drop on l

inductive Op
  | toggle          -- the mode goes on or off
  | start           -- a loader starts
  | stop            -- it ends
  | install         -- a major mode installs the slot
  | copy            -- Evil gives the buffer a copy of the default
  | major (own : Bool)  -- a new major mode, with or without its own line

def step : Op → Line → Line
  | .toggle, l => adopt (!l.on) l
  | .start, l => install { l with busy := true }
  | .stop, l => { l with busy := false }
  | .install, l => install l
  | .copy, l =>
      if l.loc = none then { l with loc := some (false, default l.on) } else l
  | .major own, l =>
      { l with loc := if own then some (false, .own) else none, busy := false }

inductive Reachable : Line → Prop
  | start : Reachable ⟨false, none, false⟩
  | step (op : Op) {l : Line} : Reachable l → Reachable (step op l)

/-- No buffer holds the default of the other setting of the mode, none wraps
the mode's format, and a running loader is drawn. -/
def Good (l : Line) : Prop :=
  l.loc ≠ some (false, default (!l.on)) ∧ l.loc ≠ some (true, default (!l.on)) ∧
    l.loc ≠ some (true, .native) ∧ (l.busy = true → slots l = 1)

instance (l : Line) : Decidable (Good l) := by unfold Good; infer_instance

/-- There are 28 lines in all, so each step is checked on every one. -/
theorem step_keeps_good (op : Op) (l : Line) (h : Good l) : Good (step op l) := by
  obtain ⟨on, loc, busy⟩ := l
  revert h
  rcases loc with _ | ⟨w, b⟩
  · cases op with
    | major own => cases own <;> cases on <;> cases busy <;> decide
    | _ => cases on <;> cases busy <;> decide
  · cases op with
    | major own => cases own <;> cases on <;> cases busy <;> cases w <;> cases b <;> decide
    | _ => cases on <;> cases busy <;> cases w <;> cases b <;> decide

theorem reachable_good {l : Line} (h : Reachable l) : Good l := by
  induction h with
  | start => decide
  | step op _ ih => exact step_keeps_good op _ ih

/-- **Never two slots**, whatever the order of the mode going on and off,
loaders, major modes and Evil. -/
theorem at_most_one_slot {l : Line} (h : Reachable l) : slots l ≤ 1 := by
  have good := reachable_good h
  obtain ⟨on, loc, busy⟩ := l
  revert good
  rcases loc with _ | ⟨w, b⟩
  · cases on <;> cases busy <;> decide
  · cases on <;> cases busy <;> cases w <;> cases b <;> decide

/-- **A running loader is always drawn**, exactly once. -/
theorem busy_is_drawn {l : Line} (h : Reachable l) (busy : l.busy = true) :
    slots l = 1 :=
  (reachable_good h).2.2.2 busy

/-- Turning the mode on or off leaves a buffer's own mode line its own. -/
theorem own_line_is_kept (l : Line) (w : Bool) (h : l.loc = some (w, .own)) :
    (shown (step .toggle l)).2 = .own := by
  obtain ⟨on, loc, busy⟩ := l
  subst h
  cases on <;> cases busy <;> cases w <;> decide

/-- On and off again gives an idle buffer its old mode line back. -/
theorem toggle_twice_restores (l : Line) (hoff : l.on = false)
    (hidle : l.busy = false)
    (hloc : l.loc = none ∨ l.loc = some (false, .old)) :
    shown (step .toggle (step .toggle l)) = shown l := by
  obtain ⟨on, loc, busy⟩ := l
  subst hoff hidle
  rcases hloc with h | h <;> simp at h <;> subst h <;> decide

/-- The first version of `adopt` only dropped the copies: turning the mode
off under a running loader left no slot to draw it. -/
theorem drop_alone_loses_the_loader :
    slots ⟨true, none, true⟩ = 1 ∧ slots (drop false ⟨true, none, true⟩) = 0 := by
  decide

/-! ## The list that holds the right part

A mode line list whose car is a string shows all its elements.  A car that
is nil or a symbol makes it a conditional: `(COND THEN ELSE)`. -/

inductive Item
  | str (s : String)
  | test (holds : Bool)    -- nil, or a symbol with its value

def text : Item → String
  | .str s => s
  | .test _ => ""

def draw : List Item → String
  | [] => ""
  | .str s :: rest => s ++ String.join (rest.map text)
  | .test true :: rest => (rest.head?.map text).getD ""
  | .test false :: rest => (rest.tail.head?.map text).getD ""

/-- **Behind the empty string every element is drawn**, whatever comes
first after it. -/
theorem all_drawn (rest : List Item) :
    draw (.str "" :: rest) = String.join (rest.map text) := by
  simp [draw]

/-- Without it, a nil first element (a segment hidden by the width) drew the
third element alone. -/
theorem leading_nil_loses_the_rest :
    draw [.test false, .str "type", .str "Top", .str "1:1"] = "Top" := by
  rfl

/-! ## Colours -/

/-- A channel `n / d` of the way from `a` to `b`, rounded. -/
def blend (a b n d : Nat) : Nat := (a * (d - n) + b * n + d / 2) / d

/-- **A blend never leaves the range of its two colours.** -/
theorem blend_between (a b n d : Nat) (hd : 0 < d) (hn : n ≤ d) :
    min a b ≤ blend a b n d ∧ blend a b n d ≤ max a b := by
  have split : (d - n) + n = d := by omega
  have low : min a b * d ≤ a * (d - n) + b * n := by
    have h1 := Nat.mul_le_mul_right (d - n) (Nat.min_le_left a b)
    have h2 := Nat.mul_le_mul_right n (Nat.min_le_right a b)
    have := Nat.mul_add (min a b) (d - n) n
    rw [split] at this; omega
  have high : a * (d - n) + b * n ≤ max a b * d := by
    have h1 := Nat.mul_le_mul_right (d - n) (Nat.le_max_left a b)
    have h2 := Nat.mul_le_mul_right n (Nat.le_max_right a b)
    have := Nat.mul_add (max a b) (d - n) n
    rw [split] at this; omega
  constructor
  · unfold blend
    rw [Nat.le_div_iff_mul_le hd]; omega
  · unfold blend
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]; omega

end Tuned.Modeline
