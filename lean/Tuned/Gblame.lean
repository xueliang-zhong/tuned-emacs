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

/-- Either case: `string-match` folds case by default. -/
def isHex (c : Char) : Bool :=
  isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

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
              -- The regexp is not anchored at the end: the source line is
              -- the leading digits of the third field.
              if hash.all isHex && orig.all isDigit &&
                  !(final.takeWhile isDigit).isEmpty then
                some (String.ofList hash, number final)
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

/-! ## Padding

`string-width` comes from Emacs's East Asian width table, which the model does
not copy.  It takes the width of a character as a parameter `w` instead, so
the theorems hold for every width table: CJK, emoji and zero-width marks. -/

def width (w : Char → Nat) : List Char → Nat
  | [] => 0
  | c :: cs => w c + width w cs

theorem width_append (w : Char → Nat) (a b : List Char) :
    width w (a ++ b) = width w a + width w b := by
  induction a with
  | nil => simp [width]
  | cons c cs ih => simp [width, ih, Nat.add_assoc]

theorem width_spaces (w : Char → Nat) (hw : w ' ' = 1) (n : Nat) :
    width w (List.replicate n ' ') = n := by
  induction n with
  | zero => simp [width]
  | succ n ih => simp [List.replicate_succ, width, hw, ih]; omega

/-- `tuned-gblame--pad`. -/
def pad (w : Char → Nat) (text : List Char) (columns : Nat) : List Char :=
  text ++ List.replicate (columns - width w text) ' '

/-- **The padded text is exactly as wide as asked, or as wide as it was.** -/
theorem pad_width (w : Char → Nat) (hw : w ' ' = 1) (text : List Char)
    (columns : Nat) :
    width w (pad w text columns) = max (width w text) columns := by
  simp [pad, width_append, width_spaces w hw]
  omega

/-- The text is kept, and only spaces follow it. -/
theorem pad_only_adds_spaces (w : Char → Nat) (text : List Char) (columns : Nat) :
    ∃ n, pad w text columns = text ++ List.replicate n ' ' :=
  ⟨_, rfl⟩

/-- No other way of adding spaces gives that width. -/
theorem pad_unique (w : Char → Nat) (hw : w ' ' = 1) (text : List Char)
    (columns n : Nat)
    (h : width w (text ++ List.replicate n ' ') = max (width w text) columns) :
    text ++ List.replicate n ' ' = pad w text columns := by
  rw [width_append, width_spaces w hw] at h
  have hn : n = columns - width w text := by omega
  simp [pad, hn]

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

/-! ## The round trip

Every porcelain output, of any number of records, reads back exactly. -/

/-- A line between a header and its content that says nothing about the
record: `committer`, `summary`, `filename`, `previous` and the like. -/
def Ignored (line : List Char) : Prop :=
  header line = none ∧ startsWith "author " line = false ∧
  startsWith "author-time " line = false ∧ startsWith "\t" line = false

/-- One record as git writes it. -/
structure Group where
  hash : List Char
  orig : List Char
  final : List Char
  /-- What follows the third field: nothing, or a space and the count. -/
  count : List Char
  author : Option (List Char)
  time : Option (List Char)
  before : List (List Char)
  between : List (List Char)
  after : List (List Char)
  content : List Char

structure Group.WellFormed (g : Group) : Prop where
  hashNe : g.hash ≠ []
  hashHex : ∀ c ∈ g.hash, isHex c = true
  origNe : g.orig ≠ []
  origDigits : ∀ c ∈ g.orig, isDigit c = true
  finalNe : g.final ≠ []
  finalDigits : ∀ c ∈ g.final, isDigit c = true
  countShape : g.count = [] ∨ ∃ rest, g.count = ' ' :: rest
  timeDigits : ∀ t, g.time = some t → ∀ c ∈ t, isDigit c = true
  before : ∀ l ∈ g.before, Ignored l
  between : ∀ l ∈ g.between, Ignored l
  after : ∀ l ∈ g.after, Ignored l

def Group.headerLine (g : Group) : List Char :=
  g.hash ++ ' ' :: (g.orig ++ ' ' :: (g.final ++ g.count))

def Group.lines (g : Group) : List (List Char) :=
  g.headerLine :: g.before ++
  (g.author.map fun a => "author ".toList ++ a).toList ++ g.between ++
  (g.time.map fun t => "author-time ".toList ++ t).toList ++ g.after ++
  ['\t' :: g.content]

def Group.render (g : Group) : List String := g.lines.map String.ofList

def Group.record (g : Group) : Record :=
  ⟨digits g.final, String.ofList g.hash,
   some ((g.author.map String.ofList).getD "?"), g.time.map digits⟩

theorem splitToken_word (a rest : List Char) (h : ∀ c ∈ a, c ≠ ' ') :
    splitToken (a ++ ' ' :: rest) = (a, rest) := by
  induction a with
  | nil => simp [splitToken]
  | cons c cs ih =>
      have hc : c ≠ ' ' := h c (by simp)
      have hcs : ∀ x ∈ cs, x ≠ ' ' := fun x hx => h x (by simp [hx])
      simp [splitToken, hc, ih hcs]

theorem splitToken_last (a : List Char) (h : ∀ c ∈ a, c ≠ ' ') :
    splitToken a = (a, []) := by
  induction a with
  | nil => simp [splitToken]
  | cons c cs ih =>
      have hc : c ≠ ' ' := h c (by simp)
      have hcs : ∀ x ∈ cs, x ≠ ' ' := fun x hx => h x (by simp [hx])
      simp [splitToken, hc, ih hcs]

theorem takeWhile_all (p : Char → Bool) (l : List Char)
    (h : ∀ c ∈ l, p c = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
      simp [List.takeWhile, h c (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem header_render (g : Group) (h : g.WellFormed) :
    header g.headerLine = some (String.ofList g.hash, digits g.final) := by
  have hexNe : ∀ c ∈ g.hash, c ≠ ' ' := by
    intro c hc hsp
    have := h.hashHex c hc
    rw [hsp] at this
    exact absurd this (by decide)
  have digitNe : ∀ c, isDigit c = true → c ≠ ' ' := by
    intro c hc hsp
    rw [hsp] at hc
    exact absurd hc (by decide)
  have horig : ∀ c ∈ g.orig, c ≠ ' ' := fun c hc => digitNe c (h.origDigits c hc)
  have hfinal : ∀ c ∈ g.final, c ≠ ' ' := fun c hc => digitNe c (h.finalDigits c hc)
  have third : ∃ rest, splitToken (g.final ++ g.count) = (g.final, rest) := by
    rcases h.countShape with hc | ⟨rest, hc⟩
    · exact ⟨[], by rw [hc, List.append_nil, splitToken_last _ hfinal]⟩
    · exact ⟨rest, by rw [hc, splitToken_word _ _ hfinal]⟩
  obtain ⟨rest, hthird⟩ := third
  obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil h.hashNe
  obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil h.origNe
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil h.finalNe
  have allHash : g.hash.all isHex = true := List.all_eq_true.mpr h.hashHex
  have allOrig : g.orig.all isDigit = true := List.all_eq_true.mpr h.origDigits
  have takeFinal : g.final.takeWhile isDigit = g.final :=
    takeWhile_all _ _ h.finalDigits
  unfold header Group.headerLine
  rw [splitToken_word _ _ hexNe]
  rw [ha] at allHash ⊢
  simp only []
  rw [splitToken_word _ _ horig]
  rw [hb] at allOrig ⊢
  simp only []
  rw [hthird]
  rw [hd] at takeFinal ⊢
  simp only []
  simp [allHash, allOrig, takeFinal, number]

theorem header_none_of_token (line : List Char)
    (h : (splitToken line).1.all isHex = false) : header line = none := by
  unfold header
  split
  · rfl
  · rename_i hash rest hne heq
    rw [heq] at h
    simp only at h
    split
    · rfl
    · split
      · rfl
      · simp [h]

theorem header_author (a : List Char) : header ("author ".toList ++ a) = none := by
  apply header_none_of_token
  have : "author ".toList ++ a = "author".toList ++ ' ' :: a := by simp
  have word : ∀ c ∈ "author".toList, c ≠ ' ' := by decide
  have bad : "author".toList.all isHex = false := by decide
  rw [this, splitToken_word _ _ word]
  exact bad

theorem header_author_time (t : List Char) :
    header ("author-time ".toList ++ t) = none := by
  apply header_none_of_token
  have : "author-time ".toList ++ t = "author-time".toList ++ ' ' :: t := by simp
  have word : ∀ c ∈ "author-time".toList, c ≠ ' ' := by decide
  have bad : "author-time".toList.all isHex = false := by decide
  rw [this, splitToken_word _ _ word]
  exact bad

theorem header_content (c : List Char) : header ('\t' :: c) = none := by
  apply header_none_of_token
  have : ('\t' : Char) ≠ ' ' := by decide
  have bad : isHex '\t' = false := by decide
  simp [splitToken, this, bad]

theorem parseAcc_append (st acc) (a b : List String) :
    parseAcc st acc (a ++ b) =
      parseAcc (parseAcc st acc a).1 (parseAcc st acc a).2 b := by
  induction a generalizing st acc with
  | nil => simp [parseAcc]
  | cons line rest ih => simp [parseAcc, ih]

theorem parseAcc_ignored (p : Pending) (acc : List Record)
    (lines : List (List Char)) (h : ∀ l ∈ lines, Ignored l) :
    parseAcc (some p) acc (lines.map String.ofList) = (some p, acc) := by
  induction lines with
  | nil => rfl
  | cons line rest ih =>
      obtain ⟨h1, h2, h3, h4⟩ := h line (by simp)
      have hstep : step (some p) line = (some p, none) := by
        simp [step, h1, h2, h3, h4]
      simp [parseAcc, hstep, ih (fun l hl => h l (by simp [hl]))]

theorem step_author (p : Pending) (a : List Char) :
    step (some p) ("author ".toList ++ a) =
      (some { p with author := some (String.ofList a) }, none) := by
  have h1 : startsWith "author " ("author ".toList ++ a) = true := by
    simp [startsWith]
  unfold step
  rw [header_author]
  simp only [h1, ite_eq_left]
  simp [dropPrefix, show "author ".length = "author ".toList.length by decide]

theorem step_time (p : Pending) (t : List Char) :
    step (some p) ("author-time ".toList ++ t) =
      (some { p with time := some (number t) }, none) := by
  have h1 : startsWith "author " ("author-time ".toList ++ t) = false := by
    simp [startsWith, List.isPrefixOf]
  have h2 : startsWith "author-time " ("author-time ".toList ++ t) = true := by
    simp [startsWith]
  unfold step
  rw [header_author_time]
  simp only [h1, h2]
  simp [dropPrefix, show "author-time ".length = "author-time ".toList.length by decide]

theorem step_content (p : Pending) (c : List Char) :
    step (some p) ('\t' :: c) =
      (none, some ⟨p.line, p.hash, some (p.author.getD "?"), p.time⟩) := by
  have h1 : startsWith "author " ('\t' :: c) = false := by
    simp [startsWith, List.isPrefixOf]
  have h2 : startsWith "author-time " ('\t' :: c) = false := by
    simp [startsWith, List.isPrefixOf]
  have h3 : startsWith "\t" ('\t' :: c) = true := by
    simp [startsWith, List.isPrefixOf]
  unfold step
  rw [header_content]
  simp [h1, h2, h3]

theorem parseAcc_group (st : Option Pending) (acc : List Record) (g : Group)
    (h : g.WellFormed) :
    parseAcc st acc g.render = (none, g.record :: acc) := by
  have hhead : step st g.headerLine =
      (some ⟨String.ofList g.hash, digits g.final, none, none⟩, none) := by
    simp [step, header_render g h]
  have htime : ∀ t, g.time = some t → number t = digits t := by
    intro t ht
    simp [number, takeWhile_all _ _ (h.timeDigits t ht)]
  unfold Group.render Group.lines
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
    List.append_assoc]
  rw [parseAcc]
  simp only [String.toList_ofList, hhead]
  rw [parseAcc_append, parseAcc_ignored _ _ _ h.before]
  cases hauthor : g.author with
  | none =>
      simp only [Option.map_none, Option.toList_none, List.map_nil, List.nil_append]
      rw [parseAcc_append, parseAcc_ignored _ _ _ h.between]
      cases ht : g.time with
      | none =>
          simp only [Option.map_none, Option.toList_none, List.map_nil, List.nil_append]
          rw [parseAcc_append, parseAcc_ignored _ _ _ h.after]
          simp only [parseAcc, String.toList_ofList, step_content]
          simp [Group.record, hauthor, ht]
      | some t =>
          simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append]
          rw [parseAcc]
          simp only [String.toList_ofList, step_time]
          rw [parseAcc_append, parseAcc_ignored _ _ _ h.after]
          simp only [parseAcc, String.toList_ofList, step_content]
          simp [Group.record, hauthor, ht, htime t ht]
  | some a =>
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
      rw [parseAcc]
      simp only [String.toList_ofList, step_author]
      rw [parseAcc_append, parseAcc_ignored _ _ _ h.between]
      cases ht : g.time with
      | none =>
          simp only [Option.map_none, Option.toList_none, List.map_nil, List.nil_append]
          rw [parseAcc_append, parseAcc_ignored _ _ _ h.after]
          simp only [parseAcc, String.toList_ofList, step_content]
          simp [Group.record, hauthor, ht]
      | some t =>
          simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append]
          rw [parseAcc]
          simp only [String.toList_ofList, step_time]
          rw [parseAcc_append, parseAcc_ignored _ _ _ h.after]
          simp only [parseAcc, String.toList_ofList, step_content]
          simp [Group.record, hauthor, ht, htime t ht]

/-- **Any porcelain output reads back to its records, newest first**, whatever
the file's lines contain, even text shaped like a header. -/
theorem parse_round_trip (groups : List Group) (h : ∀ g ∈ groups, g.WellFormed) :
    parse (groups.flatMap Group.render) = (groups.map Group.record).reverse := by
  have key : ∀ (gs : List Group), (∀ g ∈ gs, g.WellFormed) → ∀ acc,
      parseAcc none acc (gs.flatMap Group.render) =
        (none, (gs.map Group.record).reverse ++ acc) := by
    intro gs
    induction gs with
    | nil => intro _ acc; simp [parseAcc]
    | cons g rest ih =>
        intro hw acc
        rw [List.flatMap_cons, parseAcc_append,
          parseAcc_group none acc g (hw g (by simp))]
        simp [ih (fun x hx => hw x (by simp [hx]))]
  unfold parse
  rw [key groups h []]
  simp

/-! ## `git blame --porcelain` and `tuned-gblame--complete`

`--line-porcelain` repeats a commit's author and time for every line of it.
`--porcelain` writes them once, so `parse` gives the later lines a record with
no time (and the author `"?"`), and `tuned-gblame--complete` copies both from
the record of the same commit that has them. -/

/-- The record of `hash` that carries the commit's details. -/
def detailed (records : List Record) (hash : String) : Option Record :=
  records.find? fun r => r.hash == hash && r.time.isSome

def fill (records : List Record) (r : Record) : Record :=
  if r.time.isSome then r
  else
    match detailed records r.hash with
    | some known => { r with author := known.author, time := known.time }
    | none => r

def complete (records : List Record) : List Record := records.map (fill records)

/-- What git knows of each commit. -/
structure Commit where
  author : List Char
  time : List Char

def Group.withDetails (commit : List Char → Commit) (g : Group) : Group :=
  { g with author := some (commit g.hash).author, time := some (commit g.hash).time }

/-- A group as `--porcelain` may write it: with its commit's details, or with
none. -/
def Group.Porcelain (commit : List Char → Commit) (g : Group) : Prop :=
  (g.author = some (commit g.hash).author ∧ g.time = some (commit g.hash).time) ∨
  (g.author = none ∧ g.time = none)

theorem withDetails_wellFormed (commit : List Char → Commit) (g : Group)
    (h : g.WellFormed)
    (digitsOnly : ∀ c ∈ (commit g.hash).time, isDigit c = true) :
    (g.withDetails commit).WellFormed := by
  refine ⟨h.hashNe, h.hashHex, h.origNe, h.origDigits, h.finalNe, h.finalDigits,
    h.countShape, ?_, h.before, h.between, h.after⟩
  intro t ht
  simp [Group.withDetails] at ht
  subst ht
  exact digitsOnly

/-- **Completing the porcelain records gives the line-porcelain records**,
provided every commit's details appear on at least one of its lines, as git
guarantees. -/
theorem complete_porcelain (commit : List Char → Commit) (groups : List Group)
    (shape : ∀ g ∈ groups, g.Porcelain commit)
    (once : ∀ g ∈ groups, ∃ d ∈ groups, d.hash = g.hash ∧ d.time.isSome) :
    complete (groups.map Group.record).reverse =
      ((groups.map (Group.withDetails commit)).map Group.record).reverse := by
  unfold complete
  rw [List.map_reverse, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  simp only [Function.comp_apply]
  rcases shape g hg with ⟨ha, ht⟩ | ⟨ha, ht⟩
  · simp [fill, Group.record, Group.withDetails, ha, ht]
  · obtain ⟨d, hd, hhash, htime⟩ := once g hg
    have found : ∃ known, detailed (groups.map Group.record).reverse
        (String.ofList g.hash) = some known := by
      apply Option.isSome_iff_exists.mp
      simp only [detailed, List.find?_isSome]
      refine ⟨d.record, ?_, ?_⟩
      · simp only [List.mem_reverse, List.mem_map]
        exact ⟨d, hd, rfl⟩
      · simp [Group.record, hhash, htime]
    obtain ⟨known, hk⟩ := found
    have props := List.find?_some hk
    have mem := List.mem_of_find?_eq_some hk
    simp only [List.mem_reverse, List.mem_map] at mem
    obtain ⟨e, he, rfl⟩ := mem
    simp only [Bool.and_eq_true, beq_iff_eq] at props
    have same : e.hash = g.hash := String.ofList_injective props.1
    rcases shape e he with ⟨ea, et⟩ | ⟨_, et⟩
    · have hbare : (Group.record g).time = none := by simp [Group.record, ht]
      have hhash' : (Group.record g).hash = String.ofList g.hash := rfl
      simp only [fill, hbare, Option.isSome_none, Bool.false_eq_true, ite_false,
        hhash', hk]
      simp [Group.record, Group.withDetails, ea, et, same]
    · simp [Group.record, et] at props

/-! ## The display line is built once per commit

`tuned-gblame--insert` keeps the line it formatted for a commit and uses it
again. -/

def cachedMap (format : Record → String) :
    List (String × String) → List Record → List String
  | _, [] => []
  | cache, r :: rest =>
      match cache.lookup r.hash with
      | some line => line :: cachedMap format cache rest
      | none => format r :: cachedMap format ((r.hash, format r) :: cache) rest

/-- **The cache changes nothing** when a commit always formats the same. -/
theorem cachedMap_eq (format : Record → String) (records : List Record)
    (cache : List (String × String))
    (same : ∀ a ∈ records, ∀ b ∈ records, a.hash = b.hash → format a = format b)
    (sound : ∀ h line, cache.lookup h = some line →
      ∀ r ∈ records, r.hash = h → format r = line) :
    cachedMap format cache records = records.map format := by
  induction records generalizing cache with
  | nil => rfl
  | cons r rest ih =>
      have same' : ∀ a ∈ rest, ∀ b ∈ rest, a.hash = b.hash → format a = format b :=
        fun a ha b hb => same a (by simp [ha]) b (by simp [hb])
      simp only [cachedMap]
      split
      · rename_i line hit
        have here : format r = line := sound _ _ hit r (by simp) rfl
        rw [ih cache same' (fun h l hl x hx => sound h l hl x (by simp [hx]))]
        simp [here]
      · rw [ih _ same']
        · simp
        · intro h line hl x hx hxh
          rw [List.lookup_cons] at hl
          split at hl
          · rename_i eq
            have eq' : h = r.hash := by simpa using eq
            cases hl
            exact same x (by simp [hx]) r (by simp) (by rw [hxh, eq'])
          · exact sound h line hl x (by simp [hx]) hxh

/-!
## `tuned-gblame--leader`: which window follows which

A view is the window, its first line and the line of its point.  `seen` holds
both views as they were last aligned.
-/

structure View where
  window : Nat
  top : Nat
  line : Nat
deriving DecidableEq, Repr

inductive Side where
  | source
  | blame
deriving DecidableEq, Repr

def leader (seen : Option (View × View)) (source blame : View)
    (selected : Side) : Option Side :=
  match seen with
  | none => some .source
  | some (s, b) =>
      if b.window ≠ blame.window then some .source
      else if b ≠ blame ∧ selected = .blame then some .blame
      else if s ≠ source then some .source
      else if b ≠ blame then some .blame
      else none

/-- **Aligned windows stay as they are**, so following cannot feed itself. -/
theorem leader_settles (source blame : View) (selected : Side) :
    leader (some (source, blame)) source blame selected = none := by
  simp [leader]

/-- **Moving in the GBlame window moves the source**, selected or not. -/
theorem leader_blame_moved (s b blame : View) (selected : Side)
    (same : b.window = blame.window) (moved : b ≠ blame) :
    leader (some (s, b)) s blame selected = some .blame := by
  cases selected <;> simp [leader, same, moved]

/-- **Moving in the source moves the GBlame window.** -/
theorem leader_source_moved (s b source : View) (selected : Side)
    (moved : s ≠ source) :
    leader (some (s, b)) source b selected = some .source := by
  simp [leader, moved]

/-- A GBlame window not aligned yet never moves the source. -/
theorem leader_new_window (s b source blame : View) (selected : Side)
    (new : b.window ≠ blame.window) :
    leader (some (s, b)) source blame selected = some .source := by
  simp [leader, new]

/-!
## `tuned-gblame--header-p`: the two windows have as many header rows
-/

/-- A window's `header-line-format` parameter. -/
inductive Parameter where
  | unset
  | hidden
  | given
deriving DecidableEq, Repr

/-- `own` says the buffer has a header line of its own. -/
def hasHeader (p : Parameter) (own : Bool) : Bool :=
  match p with
  | .hidden => false
  | .given => true
  | .unset => own

/-- The parameter `tuned-gblame--level` gives the GBlame window. -/
def mirror (shown : Bool) : Parameter := if shown then .given else .hidden

/-- **The GBlame window has a header line exactly when the source has one.** -/
theorem header_level (p : Parameter) (own blameOwn : Bool) :
    hasHeader (mirror (hasHeader p own)) blameOwn = hasHeader p own := by
  cases p <;> cases own <;> simp [hasHeader, mirror]

/-!
## `tuned-gblame--level-rows`: line by line, both windows are as far down

`heights` are the pixel heights of the source's lines, 0 for a hidden one.
The GBlame window hides the hidden ones and starts each of the others with a
blank of that height, which raises a row but cannot make it lower than the
`natural` height of the blame's text.
-/

def blameRow (natural height : Nat) : Nat :=
  if height = 0 then 0 else max height natural

/-- Where line `n` starts below the top of the window. -/
def offset (heights : List Nat) (n : Nat) : Nat := (heights.take n).sum

/-- **Every line starts as far down in both windows**, folded, wrapped or
tall, provided no shown line is lower than the blame's own text. -/
theorem rows_level (natural : Nat) (heights : List Nat)
    (enough : ∀ h ∈ heights, h = 0 ∨ natural ≤ h) (n : Nat) :
    offset (heights.map (blameRow natural)) n = offset heights n := by
  have same : heights.map (blameRow natural) = heights := by
    induction heights with
    | nil => rfl
    | cons h rest ih =>
        have here : blameRow natural h = h := by
          unfold blameRow
          rcases enough h (by simp) with z | le
          · simp [z]
          · split <;> omega
        simp [here, ih (fun x hx => enough x (by simp [hx]))]
  rw [same]

end Tuned.Gblame
