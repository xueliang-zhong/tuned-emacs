/-
# `tuned-tagbar--flatten-imenu`: the order of the tags

```elisp
(defun tuned-tagbar--flatten-imenu (index &optional section)
  (let (items)
    (dolist (entry index)
      (if (imenu--subalist-p entry)
          (setq items (append items
                              (tuned-tagbar--flatten-imenu (cdr entry) (car entry))))
        (when (and (consp entry) (stringp (car entry)))
          ...
            (push (cons name (cdr entry)) items))))
    (nreverse items)))
```

`items` is built newest first by `push`, and `nreverse` turns it into index
order at the end.  A section was *appended*, in index order, to that reversed
list, so the final `nreverse` reversed it: a section came out backwards and
ahead of the items before it.  With two sections, the whole list came out
reversed.  The docstring says "in order".

The model keeps the shape of the index: an entry is a tag or a section holding
more entries.  `oldFlat` is the Lisp as it was, `newFlat` is the Lisp now,
which pushes the items of a section one by one; `inOrder` is what "in order"
means: the tags of the index read left to right, sections opened in place.
-/

namespace Tuned.TagbarFlatten

/-- An entry of an imenu index: a tag, or a section of entries. -/
inductive Entry where
  | tag (name : Nat)
  | section (title : Nat) (entries : List Entry)

mutual
/-- The tags of the index in order: sections are opened in place. -/
def inOrder : List Entry → List Nat
  | [] => []
  | .tag n :: rest => n :: inOrder rest
  | .section _ es :: rest => inOrder es ++ inOrder rest
end

mutual
/-- The Lisp as it was: the accumulator is newest first and a section's tags
are appended to it in index order. -/
def oldAcc : List Nat → List Entry → List Nat
  | items, [] => items
  | items, .tag n :: rest => oldAcc (n :: items) rest
  | items, .section _ es :: rest => oldAcc (items ++ oldFlat es) rest
/-- `tuned-tagbar--flatten-imenu` as it was. -/
def oldFlat (index : List Entry) : List Nat := (oldAcc [] index).reverse
end

mutual
/-- The Lisp now: a section's tags are pushed one by one, like the others. -/
def newAcc : List Nat → List Entry → List Nat
  | items, [] => items
  | items, .tag n :: rest => newAcc (n :: items) rest
  | items, .section _ es :: rest => newAcc ((newFlat es).reverse ++ items) rest
/-- `tuned-tagbar--flatten-imenu` now. -/
def newFlat (index : List Entry) : List Nat := (newAcc [] index).reverse
end

/-! ## The old order was wrong -/

/-- A section between two tags: `A`, `x y`, `B` came out as `y x A B`. -/
theorem old_puts_a_section_first_and_backwards :
    oldFlat [.tag 1, .section 0 [.tag 2, .tag 3], .tag 4] = [3, 2, 1, 4] := by
  simp [oldFlat, oldAcc]

/-- Two sections: the whole list came out reversed. -/
theorem old_reverses_two_sections :
    oldFlat [.section 0 [.tag 1, .tag 2], .section 1 [.tag 3, .tag 4]] = [4, 3, 2, 1] := by
  simp [oldFlat, oldAcc]

/-- What it should have been. -/
theorem expected_order :
    inOrder [.tag 1, .section 0 [.tag 2, .tag 3], .tag 4] = [1, 2, 3, 4] := by
  simp [inOrder]

/-- Without sections the old rule was right, which is why it went unnoticed
for plain indexes. -/
theorem old_is_right_without_sections (names : List Nat) :
    oldFlat (names.map Entry.tag) = names := by
  have h : ∀ (acc names : List Nat), oldAcc acc (names.map Entry.tag) = names.reverse ++ acc := by
    intro acc names
    induction names generalizing acc with
    | nil => simp [oldAcc]
    | cons n rest ih => simp [oldAcc, ih, List.append_assoc]
  simp [oldFlat, h]

/-! ## The new order is the index order -/

theorem newAcc_eq (items : List Nat) (index : List Entry) :
    newAcc items index = (inOrder index).reverse ++ items := by
  refine newAcc.induct
    (fun items index => newAcc items index = (inOrder index).reverse ++ items)
    (fun index => newFlat index = inOrder index) ?_ ?_ ?_ ?_ items index
  · intro items
    simp [newAcc, inOrder]
  · intro items n rest ih
    rw [newAcc, ih]
    simp [inOrder]
  · intro items title es rest ihes ihrest
    rw [newAcc, ihrest, ihes]
    simp [inOrder, List.reverse_append, List.append_assoc]
  · intro index ih
    simp [newFlat, ih]

/-- **The tags come out in index order, at every depth.** -/
theorem new_is_in_order (index : List Entry) : newFlat index = inOrder index := by
  simp [newFlat, newAcc_eq]

/-- The old rule lost no tag: the fault was the order alone. -/
theorem old_loses_no_tag (items : List Nat) (index : List Entry) :
    (oldAcc items index).length = items.length + (inOrder index).length := by
  refine oldAcc.induct
    (fun items index => (oldAcc items index).length = items.length + (inOrder index).length)
    (fun index => (oldFlat index).length = (inOrder index).length) ?_ ?_ ?_ ?_ items index
  · intro items
    simp [oldAcc, inOrder]
  · intro items n rest ih
    rw [oldAcc, ih]
    simp [inOrder]
    omega
  · intro items title es rest ihes ihrest
    rw [oldAcc, ihrest]
    simp [inOrder, ihes]
    omega
  · intro index ih
    simp [oldFlat, ih]

/-- Old and new return the same number of tags. -/
theorem old_and_new_agree_on_length (index : List Entry) :
    (oldFlat index).length = (newFlat index).length := by
  simp [oldFlat, newFlat, old_loses_no_tag, newAcc_eq]

end Tuned.TagbarFlatten
