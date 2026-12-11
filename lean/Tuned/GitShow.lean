/-
# `tuned-git-show--split-diff`: splitting a diff into a header and hunks

```elisp
(defun tuned-git-show--split-diff (text)
  "Split diff TEXT into its header and hunks.
Return (HEADER HUNKS): HEADER is the text before the first hunk and
HUNKS is a list of line lists, each starting with its `@@' line."
  (let (header hunk hunks)
    (dolist (line (split-string (string-trim-right text) "\n"))
      (cond
       ((string-prefix-p "@@" line)
        (when hunk (push (nreverse hunk) hunks))
        (setq hunk (list line)))
       (hunk (push line hunk))
       (t (push line header))))
    (when hunk (push (nreverse hunk) hunks))
    (list (mapconcat #'identity (nreverse header) "\n") (nreverse hunks))))
```

The important structural property for a viewer is that no line is lost or
duplicated: the header lines followed by the hunk lines are exactly the input
lines.  The model states that as `header ++ hunks.flatten = lines`.  It also
proves that the header contains no hunk marker and that every hunk group
starts with an `@@` line.
-/

namespace Tuned.GitShow

/-- A line is a hunk marker when it starts with `@@`. -/
def isHunk (line : List Char) : Bool :=
  line.take 2 = ['@', '@']

/-- `dropWhile` never makes a list longer. -/
theorem length_dropWhile_le (p : List Char → Bool) :
    ∀ lines : List (List Char), (lines.dropWhile p).length ≤ lines.length := by
  intro lines
  induction lines with
  | nil => simp
  | cons line rest ih =>
      rw [List.dropWhile_cons]
      split
      · simp only [List.length_cons]
        omega
      · simp

/-- Grouping with an explicit fuel.  The real function recurses on the list;
fuel makes the termination proof structural while preserving the result. -/
def groupsFuel (stop : List Char → Bool) :
    Nat → List (List Char) → List (List (List Char))
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, line :: rest =>
      (line :: rest.takeWhile (fun next => !stop next)) ::
        groupsFuel stop n (rest.dropWhile (fun next => !stop next))

/-- The hunk grouping of `tuned-git-show--split-diff`, with enough fuel. -/
def groups (stop : List Char → Bool) (lines : List (List Char)) :
    List (List (List Char)) :=
  groupsFuel stop lines.length lines

/-- Grouping never loses a line, whatever the stop predicate is. -/
theorem groupsFuel_flatten (stop : List Char → Bool) :
    ∀ (n : Nat) (lines : List (List Char)), lines.length ≤ n →
      (groupsFuel stop n lines).flatten = lines := by
  intro n
  induction n with
  | zero =>
      intro lines hlen
      have : lines = [] := by
        cases lines <;> simp at hlen ⊢
      simp [this, groupsFuel]
  | succ n ih =>
      intro lines hlen
      cases lines with
      | nil => simp [groupsFuel]
      | cons line rest =>
          simp only [groupsFuel, List.flatten_cons]
          rw [ih (rest.dropWhile (fun next => !stop next))]
          · simp [List.takeWhile_append_dropWhile, List.append_assoc]
          · have := length_dropWhile_le (fun next => !stop next) rest
            simp only [List.length_cons] at hlen
            omega

theorem groups_flatten (stop : List Char → Bool) (lines : List (List Char)) :
    (groups stop lines).flatten = lines :=
  groupsFuel_flatten stop lines.length lines (Nat.le_refl _)

/-- A group is never empty. -/
theorem groupsFuel_nonempty (stop : List Char → Bool) :
    ∀ (n : Nat) (lines : List (List Char)), lines.length ≤ n →
      ∀ group ∈ groupsFuel stop n lines, group ≠ [] := by
  intro n
  induction n with
  | zero =>
      intro lines hlen group hgroup
      have : lines = [] := by
        cases lines <;> simp at hlen ⊢
      simp [this, groupsFuel] at hgroup
  | succ n ih =>
      intro lines hlen group hgroup
      cases lines with
      | nil => simp [groupsFuel] at hgroup
      | cons line rest =>
          simp only [groupsFuel, List.mem_cons] at hgroup
          rcases hgroup with rfl | hgroup
          · simp
          · apply ih (rest.dropWhile (fun next => !stop next))
            · have hle := length_dropWhile_le (fun next => !stop next) rest
              simp only [List.length_cons] at hlen
              omega
            · exact hgroup

theorem groups_nonempty (stop : List Char → Bool) (lines : List (List Char)) :
    ∀ group ∈ groups stop lines, group ≠ [] :=
  groupsFuel_nonempty stop lines.length lines (Nat.le_refl _)

/-- `dropWhile` stops on an element that satisfies the stop predicate. -/
theorem dropWhile_head_stop (stop : List Char → Bool) :
    ∀ {lines : List (List Char)} {first rest},
      lines.dropWhile (fun next => !stop next) = first :: rest →
        stop first = true := by
  intro lines
  induction lines with
  | nil => intro first rest h; simp at h
  | cons line tail ih =>
      intro first rest h
      simp only [List.dropWhile_cons] at h
      split at h
      · rename_i hcontinue
        exact ih h
      · rename_i hstop
        simp only [List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        simpa using hstop

/-- If the first element satisfies `stop`, every group starts with an element
that satisfies `stop`. -/
theorem groupsFuel_start_with_stop (stop : List Char → Bool) :
    ∀ (n : Nat) (lines : List (List Char))
      (first : List Char) (rest : List (List Char)),
      lines.length ≤ n → lines = first :: rest → stop first = true →
        ∀ group ∈ groupsFuel stop n lines,
          ∃ f r, group = f :: r ∧ stop f = true := by
  intro n
  induction n with
  | zero =>
      intro lines first rest hlen hlines hstop group hgroup
      have : lines = [] := by
        cases lines <;> simp at hlen ⊢
      simp [this] at hlines
  | succ n ih =>
      intro lines first rest hlen hlines hstop group hgroup
      cases hlines
      simp only [groupsFuel, List.mem_cons] at hgroup
      rcases hgroup with rfl | hgroup
      · exact ⟨first, rest.takeWhile (fun next => !stop next), rfl, hstop⟩
      · cases hdrop : rest.dropWhile (fun next => !stop next) with
        | nil =>
            cases n with
            | zero => simp [groupsFuel] at hgroup
            | succ n => simp [groupsFuel, hdrop] at hgroup
        | cons next tail =>
            have hnext := dropWhile_head_stop stop hdrop
            apply ih (next :: tail) next tail
            · have hle := length_dropWhile_le (fun next => !stop next) rest
              rw [hdrop] at hle
              simp only [List.length_cons] at hlen
              omega
            · rfl
            · exact hnext
            · simpa [hdrop] using hgroup

theorem groups_start_with_stop (stop : List Char → Bool)
    (lines : List (List Char)) (first : List Char) (rest : List (List Char))
    (hlines : lines = first :: rest) (hstop : stop first = true) :
    ∀ group ∈ groups stop lines, ∃ f r, group = f :: r ∧ stop f = true :=
  groupsFuel_start_with_stop stop lines.length lines first rest
    (Nat.le_refl _) hlines hstop

/-- The header is the lines before the first hunk, and the hunks are groups
of the rest. -/
def splitDiff (lines : List (List Char)) :
    List (List Char) × List (List (List Char)) :=
  let header := lines.takeWhile (fun line => !isHunk line)
  let rest := lines.dropWhile (fun line => !isHunk line)
  (header, groups isHunk rest)

/-- The header and the hunks partition the input: no line is lost. -/
theorem splitDiff_partition (lines : List (List Char)) :
    (splitDiff lines).1 ++ (splitDiff lines).2.flatten = lines := by
  unfold splitDiff groups
  rw [← List.takeWhile_append_dropWhile (l := lines)
    (p := fun line => !isHunk line)]
  rw [groupsFuel_flatten]
  · simp [List.append_assoc]
  · exact Nat.le_refl _

/-- The header contains no hunk marker. -/
theorem splitDiff_header_has_no_hunk (lines : List (List Char)) :
    ∀ line ∈ (splitDiff lines).1, isHunk line = false := by
  unfold splitDiff
  intro line hline
  induction lines with
  | nil => simp at hline
  | cons first rest ih =>
      simp only [List.takeWhile_cons] at hline
      split at hline
      · rename_i hfirst
        simp only [List.mem_cons] at hline
        rcases hline with rfl | hline
        · simpa using hfirst
        · exact ih hline
      · simp at hline

/-- Every hunk group starts with an `@@` line, provided there is a hunk. -/
theorem splitDiff_hunk_starts_with_hunk (lines : List (List Char))
    (hrest : (splitDiff lines).2 ≠ []) :
    ∀ group ∈ (splitDiff lines).2, ∃ first rest,
      group = first :: rest ∧ isHunk first = true := by
  unfold splitDiff at hrest ⊢
  intro group hgroup
  have hne : lines.dropWhile (fun line => !isHunk line) ≠ [] := by
    intro hnil
    apply hrest
    unfold groups
    simp [groupsFuel, hnil]
  cases hdrop : lines.dropWhile (fun line => !isHunk line) with
  | nil => contradiction
  | cons first rest =>
      have hfirst := dropWhile_head_stop isHunk hdrop
      have hgroup' : group ∈ groups isHunk (first :: rest) := by
        simpa [groups, hdrop] using hgroup
      exact groups_start_with_stop isHunk (first :: rest) first rest rfl hfirst
        group hgroup'

end Tuned.GitShow
