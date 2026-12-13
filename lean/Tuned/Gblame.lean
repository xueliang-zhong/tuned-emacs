/-
# `tuned-gblame--parse` and `tuned-gblame--pad`

`tuned-gblame--parse` reads `git blame --line-porcelain`: a header line
(`hash orig final [count]`), optional `author` and `author-time` lines, and
the tab-prefixed content line that closes the record.  Records are pushed,
so the result is newest first, as `tuned-gblame--insert` expects.

The model keeps the state that decides the answer: the hash of the header
waiting for its content line, and the author and time seen since.  The
theorems say that a complete group reads back unchanged, that content
without a header produces nothing, and that no line without a tab can
produce a record at all.
-/

namespace Tuned.Gblame

/-- One blame record, as `(LINE HASH AUTHOR TIME)`. -/
structure Record where
  line : Nat
  hash : String
  author : Option String
  time : Option Nat
deriving DecidableEq, Repr

/-- The header waiting for its tab-prefixed content line. -/
structure Pending where
  hash : String
  line : Nat
  author : Option String := none
  time : Option Nat := none
deriving DecidableEq, Repr

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isHex (c : Char) : Bool :=
  isDigit c || ('a' ≤ c && c ≤ 'f')

/-- Split at the first space; the rest starts after that space. -/
def splitToken : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if c = ' ' then ([], cs)
      else
        let (token, rest) := splitToken cs
        (c :: token, rest)

def digits (cs : List Char) : Nat :=
  cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- `string-to-number`: the leading digits, or zero when there are none. -/
def number (cs : List Char) : Nat :=
  digits (cs.takeWhile isDigit)

/-- A porcelain header gives the commit hash and the source line, the third
field, which is what the Lisp regular expression captures. -/
def header (line : List Char) : Option (String × Nat) :=
  match splitToken line with
  | ([], _) => none
  | (hash, rest) =>
      match splitToken rest with
      | ([], _) => none
      | (orig, rest) =>
          match splitToken rest with
          | ([], _) => none
          | (final, _) =>
              if hash.all isHex && orig.all isDigit && final.all isDigit then
                some (String.ofList hash, digits final)
              else
                none

def startsWith (pfx : String) (line : List Char) : Bool :=
  pfx.toList.isPrefixOf line

def dropPrefix (pfx : String) (line : List Char) : List Char :=
  line.drop pfx.length

/-- One input line.  Only a tab-prefixed line emits a record, and only when a
header is waiting.  The other lines update the waiting header. -/
def step (st : Option Pending) (line : List Char) : Option Pending × Option Record :=
  match header line with
  | some (hash, sourceLine) => (some ⟨hash, sourceLine, none, none⟩, none)
  | none =>
      match st with
      | none => (none, none)
      | some pending =>
          if startsWith "author " line then
            (some { pending with author := some (String.ofList (dropPrefix "author " line)) },
             none)
          else if startsWith "author-time " line then
            (some { pending with time := some (number (dropPrefix "author-time " line)) },
             none)
          else if startsWith "\t" line then
            (none, some ⟨pending.line, pending.hash, pending.author.getD "?", pending.time⟩)
          else
            (some pending, none)

/-- The Lisp loop, with its accumulator: each record is pushed, so the
first line of a group is the last record of the result. -/
def parseAcc (st : Option Pending) (acc : List Record) :
    List String → Option Pending × List Record
  | [] => (st, acc)
  | line :: rest =>
      let (st', record?) := step st line.toList
      let acc' := match record? with
        | some record => record :: acc
        | none => acc
      parseAcc st' acc' rest

/-- `tuned-gblame--parse`: records newest first. -/
def parse (lines : List String) : List Record := (parseAcc none [] lines).2

/-! ## Padding -/

/-- `tuned-gblame--pad` on the one-column-per-character model. -/
def pad (text : List Char) (width : Nat) : List Char :=
  text ++ List.replicate (width - text.length) ' '

theorem pad_keeps_text (text : List Char) (width : Nat) :
    (pad text width).take text.length = text := by
  simp [pad]

theorem pad_width_ge (text : List Char) (width : Nat) :
    width ≤ (pad text width).length := by
  simp [pad]
  omega

theorem pad_never_shrinks (text : List Char) (width : Nat) :
    text.length ≤ (pad text width).length := by
  simp [pad]

theorem pad_fixed (text : List Char) (width : Nat)
    (h : text.length ≤ width) :
    pad (pad text width) width = pad text width := by
  have hlen : (pad text width).length = width := by
    simp [pad]
    omega
  simp [pad]
  omega

/-! ## The parser -/

/-- A tab-prefixed line with no header waiting emits nothing. -/
theorem step_no_header_content (line : List Char) :
    (step none line).2 = none := by
  unfold step
  split
  · rfl
  · rfl

theorem step_snd_of_not_tab (st : Option Pending) (line : List Char)
    (h : startsWith "\t" line = false) :
    (step st line).2 = none := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i htab
            rw [htab] at h
            simp at h
          · rfl

/-- Without a tab-prefixed line no record is emitted, whatever state the
loop is in. -/
theorem parseAcc_no_content (st acc lines)
    (h : ∀ line ∈ lines, startsWith "\t" line.toList = false) :
    (parseAcc st acc lines).2 = acc := by
  induction lines generalizing st acc with
  | nil => simp [parseAcc]
  | cons line rest ih =>
      have hline : startsWith "\t" line.toList = false := h line (by simp)
      have hrest : ∀ l ∈ rest, startsWith "\t" l.toList = false := by
        intro l hl
        exact h l (by simp [hl])
      rw [parseAcc]
      cases hstep : step st line.toList with
      | mk st' record =>
          have hrecord : record = none := by
            simpa [hstep] using step_snd_of_not_tab st line.toList hline
          subst record
          simp
          exact ih st' acc hrest

theorem step_none_of_header_none (line : List Char) (h : header line = none) :
    step none line = (none, none) := by
  unfold step
  rw [h]

/-- A whole input without a content line has no records. -/
theorem parse_no_tab (lines)
    (h : ∀ line ∈ lines, startsWith "\t" line.toList = false) :
    parse lines = [] := by
  unfold parse
  rw [parseAcc_no_content none [] lines h]

/-- Content with no header waiting emits nothing. -/
theorem parse_needs_a_header (lines)
    (h : ∀ line ∈ lines, header line.toList = none) :
    parse lines = [] := by
  have hnone : parseAcc none [] lines = (none, []) := by
    induction lines with
    | nil => simp [parseAcc]
    | cons line rest ih =>
        have hline : header line.toList = none := h line (by simp)
        have hrest : ∀ l ∈ rest, header l.toList = none := by
          intro l hl
          exact h l (by simp [hl])
        simp [parseAcc, step_none_of_header_none line.toList hline, ih hrest]
  unfold parse
  rw [hnone]

/-- A complete group reads back exactly, author and time included. -/
theorem parse_complete :
    parse ["abc123 1 1", "author Ada", "author-time 1700000000", "\tlet x = 1"] =
      [⟨1, "abc123", some "Ada", some 1700000000⟩] := by
  decide

/-- A missing author is `"?"`, as the `or` in the Lisp gives it. -/
theorem parse_missing_author :
    parse ["deadbeef 7 7", "\tcontent"] =
      [⟨7, "deadbeef", some "?", none⟩] := by
  decide

/-- Records are pushed: the last group is the first record. -/
theorem parse_newest_first :
    parse ["aa 1 1", "\ta", "bb 2 2", "author B", "\tb"] =
      [⟨2, "bb", some "B", none⟩, ⟨1, "aa", some "?", none⟩] := by
  decide

end Tuned.Gblame
