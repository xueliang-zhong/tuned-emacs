/-
# `tuned-git-core-entries` and `tuned-git-core-subject`: reading git's output

```elisp
(defun tuned-git-core-entries (status)
  (let ((records (cdr (split-string status "\0" t)))
        staged unstaged untracked)
    (while records
      (let ((line (pop records)))
        (when (>= (length line) 3)
          (let ((x (aref line 0)) (y (aref line 1)) (path (substring line 3)))
            (when (or (memq x '(?R ?C)) (memq y '(?R ?C)))
              (pop records))
            (if (and (eq x ??) (eq y ??))
                (push (cons "untracked" path) untracked)
              (unless (memq x '(?\s ?! ??))
                (push (cons (tuned-git-core--label x) path) staged))
              (unless (memq y '(?\s ?! ??))
                (push (cons (tuned-git-core--label y) path) unstaged)))))))
    (list (nreverse staged) (nreverse unstaged) (nreverse untracked))))

(defun tuned-git-core-subject (log)
  (let ((line (car (split-string log "\n"))))
    (if (string-match "\\`[0-9a-f]+ \\(?:([^)]*) \\)?\\(.*\\)\\'" line)
        (match-string 1 line)
      "")))
```

`git status --porcelain=v1 -z` writes `XY path` records.  A rename or copy
is followed by a second record holding only the old path, and that record must
not be read as a status line: a file may be called `?? a` or `M  b`.

`git log --oneline --decorate` writes `hash (refs) subject`, the parenthesised
refs only on commits that have refs.

The model states records and lines as `List Char`.
-/

namespace Tuned.GitPorcelain

abbrev Str := List Char

/-- One file entry: the label and the path. -/
structure Entry where
  label : Str
  path : Str
  deriving DecidableEq, Repr

/-- `tuned-git-core--label`. -/
def label (c : Char) : Str :=
  if c = 'M' then "modified".toList
  else if c = 'A' then "new file".toList
  else if c = 'D' then "deleted".toList
  else if c = 'R' then "renamed".toList
  else if c = 'C' then "copied".toList
  else if c = 'U' then "unmerged".toList
  else if c = '?' then "untracked".toList
  else "changed".toList

/-- `(memq c '(?\s ?! ??))`: a column that says "nothing here". -/
def blank (c : Char) : Bool := c = ' ' || c = '!' || c = '?'

/-- `(memq c '(?R ?C))`. -/
def isRC (c : Char) : Bool := c = 'R' || c = 'C'

abbrev Result := List Entry × List Entry × List Entry

/-- What a record with status columns X, Y and path P adds. -/
def contribOf (x y : Char) (p : Str) : Result :=
  if x = '?' ∧ y = '?' then ([], [], [⟨"untracked".toList, p⟩])
  else
    ((if blank x then [] else [⟨label x, p⟩]),
     (if blank y then [] else [⟨label y, p⟩]), [])

/-- What one record of length at least 3 adds: staged, unstaged, untracked. -/
def contribution (line : Str) : Result :=
  contribOf (line.getD 0 ' ') (line.getD 1 ' ') (line.drop 3)

/-- The record after LINE is the old path of a rename or copy, and is skipped. -/
def skipsOld (line : Str) : Bool :=
  decide (3 ≤ line.length) && (isRC (line.getD 0 ' ') || isRC (line.getD 1 ' '))

/-- What is left to read after LINE: the old-path record is dropped. -/
def afterRecord (line : Str) (rest : List Str) : List Str :=
  if skipsOld line then rest.drop 1 else rest

theorem afterRecord_length_le (line : Str) (rest : List Str) :
    (afterRecord line rest).length ≤ rest.length := by
  unfold afterRecord
  split
  · simp
  · exact Nat.le_refl _

/-- `tuned-git-core-entries` after the header record has been dropped. -/
def go : List Str → Result
  | [] => ([], [], [])
  | line :: rest =>
      if line.length < 3 then go rest
      else
        let c := contribution line
        let r := go (afterRecord line rest)
        (c.1 ++ r.1, c.2.1 ++ r.2.1, c.2.2 ++ r.2.2)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals
    have := afterRecord_length_le line rest
    omega

/-- Records shorter than a status line are ignored. -/
theorem short_record_ignored (line : Str) (rest : List Str)
    (h : line.length < 3) : go (line :: rest) = go rest := by
  rw [go]
  simp [h]

/-- The old-path record of a rename is never read as a status line, however
it looks: the result does not depend on it. -/
theorem rename_ignores_old_path (line old : Str) (rest : List Str)
    (h3 : 3 ≤ line.length) (hrc : isRC (line.getD 0 ' ') = true ∨ isRC (line.getD 1 ' ') = true) :
    go (line :: old :: rest) =
      (let c := contribution line
       let r := go rest
       (c.1 ++ r.1, c.2.1 ++ r.2.1, c.2.2 ++ r.2.2)) := by
  have hskip : skipsOld line = true := by
    unfold skipsOld
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨h3, hrc⟩
  rw [go]
  have hlt : ¬ line.length < 3 := by omega
  simp [hlt, afterRecord, hskip]

/-- A file called `?? a` renamed away: a record shaped like an untracked file
in the old-path slot adds nothing. -/
theorem old_path_that_looks_untracked_is_ignored :
    go ["R  new".toList, "?? a".toList] =
      ([⟨"renamed".toList, "new".toList⟩], [], []) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-! ## Statuses -/

/-- A conflicted file (`UU`, both modified) is listed in both the staged and
the unstaged section: the model records this as it is, not as a defect. -/
theorem unmerged_is_listed_twice :
    go ["UU f".toList] =
      ([⟨"unmerged".toList, "f".toList⟩], [⟨"unmerged".toList, "f".toList⟩], []) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-- An ignored file (`!!`) adds nothing. -/
theorem ignored_adds_nothing : go ["!! f".toList] = ([], [], []) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-- An untracked file adds one untracked entry and nothing else. -/
theorem untracked_only : go ["?? f".toList] =
    ([], [], [⟨"untracked".toList, "f".toList⟩]) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-- A file staged and then changed again appears in both sections. -/
theorem modified_twice : go ["MM f".toList] =
    ([⟨"modified".toList, "f".toList⟩], [⟨"modified".toList, "f".toList⟩], []) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-- A path with spaces keeps them: `-z` records carry raw paths. -/
theorem path_with_spaces : go ["A  my file".toList] =
    ([⟨"new file".toList, "my file".toList⟩], [], []) := by
  simp [go, contribution, contribOf, afterRecord, skipsOld, label, blank, isRC]

/-- One record adds at most two entries. -/
theorem contribOf_size (x y : Char) (p : Str) :
    (contribOf x y p).1.length + (contribOf x y p).2.1.length +
      (contribOf x y p).2.2.length ≤ 2 := by
  unfold contribOf
  by_cases h : x = '?' ∧ y = '?'
  · simp [h]
  · simp only [h, ite_false]
    split <;> split <;> simp

theorem contribution_size (line : Str) :
    (contribution line).1.length + (contribution line).2.1.length +
      (contribution line).2.2.length ≤ 2 :=
  contribOf_size _ _ _

/-- Every record adds at most two entries, so the three lists together never
exceed twice the record count. -/
theorem entries_bounded (records : List Str) :
    (go records).1.length + (go records).2.1.length + (go records).2.2.length
      ≤ 2 * records.length := by
  induction records using go.induct with
  | case1 => simp [go]
  | case2 line rest h ih =>
      rw [go]
      simp only [h, ite_true]
      simp only [List.length_cons]
      omega
  | case3 line rest h ih =>
      rw [go]
      simp only [h, ite_false, List.length_append, List.length_cons]
      have hc := contribution_size line
      have hr := afterRecord_length_le line rest
      omega

/-! ## The subject of the newest commit -/

/-- `[0-9a-f]`. -/
def isHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The optional `(refs) ` group of the Lisp regexp: it is taken whenever the
text starts with `(`, then has no `)` and then `) `. -/
def decorated (s : Str) : Option Str :=
  match s with
  | '(' :: rest =>
      let inner := rest.takeWhile (· ≠ ')')
      match rest.drop inner.length with
      | ')' :: ' ' :: after => some after
      | _ => none
  | _ => none

/-- `tuned-git-core-subject` for one log line, as the Lisp was. -/
def subject (line : Str) : Str :=
  let hash := line.takeWhile isHex
  match line.drop hash.length with
  | ' ' :: rest => if hash = [] then [] else (decorated rest).getD rest
  | _ => []

/-- The Lisp now: a decoration is taken only when it starts with `HEAD`, as
the decoration of the newest commit always does. -/
def decoratedHead (s : Str) : Option Str :=
  match s with
  | '(' :: 'H' :: 'E' :: 'A' :: 'D' :: rest =>
      let inner := rest.takeWhile (· ≠ ')')
      match rest.drop inner.length with
      | ')' :: ' ' :: after => some after
      | _ => none
  | _ => none

/-- `tuned-git-core-subject` for one log line, as the Lisp is now. -/
def subjectFixed (line : Str) : Str :=
  let hash := line.takeWhile isHex
  match line.drop hash.length with
  | ' ' :: rest => if hash = [] then [] else (decoratedHead rest).getD rest
  | _ => []

/-- A subject that starts with a parenthesised word is cut when the commit has
no decoration: `abc1 (WIP) fix` gave `fix`. -/
theorem old_subject_loses_a_leading_parenthesis :
    subject "abc1 (WIP) fix".toList = "fix".toList := by
  decide

/-- With the decoration the same subject is intact. -/
theorem old_subject_with_decoration :
    subject "abc1 (HEAD -> main) (WIP) fix".toList = "(WIP) fix".toList := by
  decide

/-- The new rule keeps it without a decoration... -/
theorem fixed_subject_without_decoration :
    subjectFixed "abc1 (WIP) fix".toList = "(WIP) fix".toList := by
  decide

/-- ...and still strips the decoration of the newest commit... -/
theorem fixed_subject_with_decoration :
    subjectFixed "abc1 (HEAD -> main, origin/main) (WIP) fix".toList = "(WIP) fix".toList := by
  decide

/-- ...also when the head is detached. -/
theorem fixed_subject_detached :
    subjectFixed "abc1 (HEAD) fix".toList = "fix".toList := by
  decide

/-- Plain subjects are unchanged by the new rule. -/
theorem fixed_subject_plain :
    subjectFixed "abc1 fix the thing".toList = "fix the thing".toList := by
  decide

/-- A subject that is only a parenthesised word is kept whole. -/
theorem fixed_subject_only_parenthesis :
    subjectFixed "abc1 (x)".toList = "(x)".toList := by
  decide

/-- A line that does not start with a hash gives no subject. -/
theorem subject_needs_a_hash :
    subjectFixed " fix".toList = [] ∧ subjectFixed "".toList = [] := by
  decide


/-! ## The log format: why the subject needed a delimiter

`--oneline --decorate` joins hash, refs and subject with spaces, and writes the
refs in parentheses only when there are some.  A commit with the refs `WIP`
and the subject `fix` and a commit with no refs and the subject `(WIP) fix`
print the same line.  No parser can be right for both.  The status view now
asks git for `%h<TAB>%D<TAB>%s`. -/

/-- A log line of `--oneline --decorate`: hash, refs in parentheses if any,
subject. -/
def renderOld (hash refs subject : Str) : Str :=
  hash ++ ' ' :: (if refs = [] then subject else '(' :: (refs ++ ") ".toList ++ subject))

/-- **Two different commits print the same line**, so the old format cannot be
parsed back. -/
theorem old_format_is_ambiguous :
    renderOld "abc1".toList "WIP".toList "fix".toList =
        renderOld "abc1".toList [] "(WIP) fix".toList ∧
      ("WIP".toList, "fix".toList) ≠ ([], "(WIP) fix".toList) := by
  decide

/-- A log line of the tab format: `%h<TAB>%D<TAB>%s`. -/
def renderTab (hash refs subject : Str) : Str :=
  hash ++ '\t' :: (refs ++ '\t' :: subject)

/-- `tuned-git-core-log-fields`: hash of hex digits, a tab, refs without a tab,
a tab, the rest. -/
def fields (line : Str) : Option (Str × Str × Str) :=
  let hash := line.takeWhile isHex
  match line.drop hash.length with
  | '\t' :: rest =>
      if hash = [] then none
      else
        let refs := rest.takeWhile (· ≠ '\t')
        match rest.drop refs.length with
        | '\t' :: subject => some (hash, refs, subject)
        | _ => none
  | _ => none

theorem takeWhile_then_stop (p : Char → Bool) (h : Str) (d : Char) (x : Str)
    (hall : ∀ c ∈ h, p c = true) (hd : p d = false) :
    (h ++ d :: x).takeWhile p = h ∧ (h ++ d :: x).drop h.length = d :: x := by
  induction h with
  | nil => simp [hd]
  | cons c rest ih =>
      have hc := hall c (by simp)
      have := ih (fun e he => hall e (by simp [he]))
      simp [List.takeWhile_cons, hc, this.1, this.2]

/-- **The tab format reads back exactly what was written**: any hash of hex
digits, any refs without a tab, any subject, `(WIP)` first or not. -/
theorem fields_round_trip (hash refs subject : Str) (hne : hash ≠ [])
    (hhex : ∀ c ∈ hash, isHex c = true) (hrefs : '\t' ∉ refs) :
    fields (renderTab hash refs subject) = some (hash, refs, subject) := by
  have tab_not_hex : isHex '\t' = false := by decide
  have h1 := takeWhile_then_stop isHex hash '\t' (refs ++ '\t' :: subject) hhex tab_not_hex
  have h2 := takeWhile_then_stop (· ≠ '\t') refs '\t' subject
    (fun c hc => by
      have : c ≠ '\t' := fun e => hrefs (e ▸ hc)
      simpa using this)
    (by simp)
  unfold fields renderTab
  simp only [h1.1, h1.2, ite_eq_right hne, h2.1, h2.2]

/-- The subject `(WIP) fix` with no refs is a subject. -/
theorem wip_subject_is_a_subject :
    fields "abc1\t\t(WIP) fix".toList = some ("abc1".toList, [], "(WIP) fix".toList) := by
  decide

/-- Refs and the same subject are refs and a subject. -/
theorem refs_and_wip_subject :
    fields "abc1\tHEAD -> main\t(WIP) fix".toList
      = some ("abc1".toList, "HEAD -> main".toList, "(WIP) fix".toList) := by
  decide

/-- A subject may hold tabs: only the first two separate fields. -/
theorem subject_may_hold_tabs :
    fields "abc1\t\ta\tb".toList = some ("abc1".toList, [], "a\tb".toList) := by
  decide

/-- The old space format is not read. -/
theorem old_format_is_not_read : fields "abc1 (WIP) fix".toList = none := by
  decide

/-! ## The subject as the Lisp reads it now

`tuned-git-core-log-format` separates hash, ref names and subject by tabs, so
nothing in a subject can be taken for a decoration.  `subject` and
`subjectFixed` above model the space-separated format that is gone. -/

def noTab (s : Str) : Str := s.takeWhile (· ≠ '\t')

/-- `string-match` folds case, so `[0-9a-f]` takes capitals too. -/
def hexEither (c : Char) : Bool := isHex c || ('A' ≤ c && c ≤ 'F')

/-- `tuned-git-core-subject` on the first line of the log. -/
def subjectTabs (line : Str) : Str :=
  let hash := noTab line
  if hash = [] ∨ ¬ hash.all hexEither then [] else
  match line.drop hash.length with
  | '\t' :: rest =>
      match rest.drop (noTab rest).length with
      | '\t' :: subj => subj
      | _ => []
  | _ => []

theorem noTab_append (a b : Str) (h : ∀ c ∈ a, c ≠ '\t') :
    noTab (a ++ '\t' :: b) = a := by
  induction a with
  | nil => simp [noTab]
  | cons c cs ih =>
      have hc : c ≠ '\t' := h c (by simp)
      have ih' := ih (fun x hx => h x (by simp [hx]))
      simp only [noTab] at ih' ⊢
      simp [hc]
      simpa using ih'

/-- **Every subject comes back unchanged**, whatever it holds: parentheses,
tabs or text shaped like a hash. -/
theorem subjectTabs_exact (hash refs subj : Str) (hne : hash ≠ [])
    (hhex : ∀ c ∈ hash, isHex c = true) (hrefs : ∀ c ∈ refs, c ≠ '\t') :
    subjectTabs (hash ++ '\t' :: (refs ++ '\t' :: subj)) = subj := by
  have htab : ∀ c ∈ hash, c ≠ '\t' := by
    intro c hc e
    have := hhex c hc
    rw [e] at this
    exact absurd this (by decide)
  have hall : hash.all hexEither = true :=
    List.all_eq_true.mpr fun c hc => by simp [hexEither, hhex c hc]
  unfold subjectTabs
  rw [noTab_append _ _ htab]
  simp [hne, hall, noTab_append _ _ hrefs]

end Tuned.GitPorcelain
