/-
# `tuned-worker--valid-row-p` and `tuned-worker-seed`

The documentation cache is written by a child Emacs and read by the parent.
A row from that file is untrusted input, so `tuned-worker--valid-row-p` checks
its exact shape before `tuned-worker-seed` puts it into the hash table.  The
model keeps the two parts that decide the answer: the row shape (three
strings, two integers, an absolute path) and the cache membership test.  The
theorems say that an invalid row adds nothing, that seeding never drops a
name already in the cache, and that the number added is at most the
number of rows offered.  The model does not limit the size of the file itself.
-/

namespace Tuned.WorkerSeed

/-- One JSON value of a cached row. -/
inductive Value where
  | str (s : String)
  | int (i : Int)
deriving DecidableEq, Repr

/-- A row after validation. -/
structure Row where
  name : String
  doc : String
  path : String
  mtime : Int
  size : Int
deriving DecidableEq, Repr

def isAbsolute (path : String) : Bool :=
  path.toList.head? = some '/'

/-- The shape `tuned-worker--row` writes, and nothing else. -/
def validRow : List Value → Bool
  | [.str _, .str _, .str path, .int _, .int _] => isAbsolute path
  | _ => false

/-- The validated row, or none when the shape is wrong. -/
def toRow : List Value → Option Row
  | [.str name, .str doc, .str path, .int mtime, .int size] =>
      if isAbsolute path then some ⟨name, doc, path, mtime, size⟩ else none
  | _ => none

theorem validRow_accepts (row : Row) (h : isAbsolute row.path = true) :
    validRow [.str row.name, .str row.doc, .str row.path,
              .int row.mtime, .int row.size] = true := by
  simp [validRow, h]

theorem validRow_rejects_relative (name doc path : String) (mtime size : Int)
    (h : isAbsolute path = false) :
    validRow [.str name, .str doc, .str path, .int mtime, .int size] = false := by
  simp [validRow, h]

theorem validRow_rejects_short (row : List Value) (h : row.length ≠ 5) :
    validRow row = false := by
  cases row with
  | nil => simp [validRow]
  | cons a r =>
      cases r with
      | nil => simp [validRow]
      | cons b r =>
          cases r with
          | nil => simp [validRow]
          | cons c r =>
              cases r with
              | nil => simp [validRow]
              | cons d r =>
                  cases r with
                  | nil => simp [validRow]
                  | cons e r =>
                      cases r with
                      | nil => simp at h
                      | cons f r => simp [validRow]

theorem validRow_length (row : List Value) (h : validRow row = true) :
    row.length = 5 := by
  by_cases hlen : row.length = 5
  · exact hlen
  · have hfalse := validRow_rejects_short row hlen
    rw [hfalse] at h
    simp at h

/-- The cache is a list of (name . doc) pairs, as the hash table is observed. -/
structure Cache where
  entries : List (String × String)
deriving DecidableEq, Repr

def mem (name : String) (cache : Cache) : Bool :=
  cache.entries.any fun entry => decide (entry.1 = name)

def insert (row : Row) (cache : Cache) : Cache :=
  { entries := (row.name, row.doc) :: cache.entries }

theorem mem_insert_self (row : Row) (cache : Cache) :
    mem row.name (insert row cache) = true := by
  simp [mem, insert]

theorem mem_insert_of_mem (row : Row) (cache : Cache) (name : String)
    (h : mem name cache = true) :
    mem name (insert row cache) = true := by
  simp [mem, insert] at h ⊢
  by_cases hname : row.name = name
  · simp [hname]
  · simp [hname, h]

/-- One row is offered to the cache when it validates, the command is known,
its file stamp still matches, and the name is not already there. -/
def accepted (known : String → Bool) (stampOk : String → Int → Int → Bool)
    (row : Row) : Bool :=
  known row.name && stampOk row.path row.mtime row.size

def seedAux (known : String → Bool) (stampOk : String → Int → Int → Bool) :
    List (List Value) → Nat → Cache → Nat × Cache
  | [], added, cache => (added, cache)
  | row :: rows, added, cache =>
      match toRow row with
      | none => seedAux known stampOk rows added cache
      | some r =>
          if accepted known stampOk r && !mem r.name cache then
            seedAux known stampOk rows (added + 1) (insert r cache)
          else
            seedAux known stampOk rows added cache

/-- `tuned-worker-seed` with an empty starting count. -/
def seed (known : String → Bool) (stampOk : String → Int → Int → Bool)
    (rows : List (List Value)) (cache : Cache) : Nat × Cache :=
  seedAux known stampOk rows 0 cache

/-- A name already in the cache is still there after seeding. -/
theorem seedAux_preserves_mem (known stampOk rows added cache name) :
    mem name cache = true →
      mem name (seedAux known stampOk rows added cache).2 = true := by
  induction rows generalizing added cache with
  | nil => intro h; simp [seedAux, h]
  | cons row rest ih =>
      intro h
      unfold seedAux
      split
      · exact ih added cache h
      · rename_i r hr
        split
        · exact ih (added + 1) (insert r cache)
            (mem_insert_of_mem r cache name h)
        · exact ih added cache h

/-- Nothing offered to the cache adds more than one entry per row. -/
theorem seedAux_added_le (known stampOk rows added cache) :
    (seedAux known stampOk rows added cache).1 ≤ added + rows.length := by
  induction rows generalizing added cache with
  | nil => simp [seedAux]
  | cons row rest ih =>
      unfold seedAux
      split
      · have := ih added cache
        simp at this ⊢
        omega
      · rename_i r hr
        split
        · have := ih (added + 1) (insert r cache)
          simp at this ⊢
          omega
        · have := ih added cache
          simp at this ⊢
          omega

theorem seed_added_le (known stampOk rows cache) :
    (seed known stampOk rows cache).1 ≤ rows.length := by
  simpa [seed] using seedAux_added_le known stampOk rows 0 cache

/-- No row that fails validation changes the cache or the count. -/
theorem seedAux_ignores_invalid (known stampOk rows added cache)
    (h : ∀ row ∈ rows, toRow row = none) :
    seedAux known stampOk rows added cache = (added, cache) := by
  induction rows generalizing added cache with
  | nil => simp [seedAux]
  | cons row rest ih =>
      have hrow : toRow row = none := h row (by simp)
      have hrest : ∀ r ∈ rest, toRow r = none := by
        intro r hr
        exact h r (by simp [hr])
      simp [seedAux, hrow, ih added cache hrest]

/-- A row with the wrong shape adds nothing, even when every other check
would pass. -/
theorem seed_ignores_a_bad_shape (name doc path : String) (mtime size : Int)
    (known : String → Bool) (stampOk : String → Int → Int → Bool)
    (h : isAbsolute path = false) :
    seed known stampOk
      [[.str name, .str doc, .str path, .int mtime, .int size]] ⟨[]⟩ =
      (0, ⟨[]⟩) := by
  simp [seed, seedAux, toRow, h]

end Tuned.WorkerSeed
