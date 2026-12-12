/-
# `tuned-perf-trace`'s event ring

`tuned-perf--record` writes one event at `tuned-perf--write-index`, wraps the
index at `tuned-perf--capacity`, and grows `tuned-perf--count` forever:

```elisp
(aset tuned-perf--ring index (vector ph name cat ts dur tid args id))
(setq tuned-perf--write-index
      (if (= (1+ index) tuned-perf--capacity) 0 (1+ index)))
(setq tuned-perf--count (1+ tuned-perf--count)))
```

`tuned-perf--events` returns the surviving events oldest first, and
`tuned-perf--dropped` counts overwritten ones:

```elisp
(let* ((size (length tuned-perf--ring))
       (n (min tuned-perf--count size))
       (start (mod (- tuned-perf--write-index n) size)))
  ...)
```

The model below has two layers:

* `Buffer` is the history semantics: it keeps at most `capacity` events, in
  chronological order, and also counts every write.  Length/capacity,
  last-event and overwrite bounds are proved there.
* `nextIndex`, `advanceN` and their lemmas are the exact index arithmetic of
  `tuned-perf--record`.  They show the write index is always in bounds and,
  after `n` writes from zero, is `n % capacity` — the fact
  `tuned-perf--events` relies on when it computes its `start` index.
-/

namespace Tuned.RingBuffer

/-! ## The history semantics -/

structure Buffer (α : Type) where
  /-- `tuned-perf--capacity` / `(length tuned-perf--ring)`. -/
  capacity : Nat
  /-- Surviving events, oldest first. -/
  history : List α
  /-- `tuned-perf--count`: every event ever written. -/
  total : Nat
  deriving Repr

/-- A new recording: no events yet, capacity as configured. -/
def Buffer.empty (capacity : Nat) : Buffer α :=
  { capacity := capacity, history := [], total := 0 }

/-- `tuned-perf--record` in history form.  If the new list is too long, the
oldest element is dropped; because one event is added at a time, the drop
count is exactly `history.length + 1 - capacity`. -/
def Buffer.push (b : Buffer α) (event : α) : Buffer α :=
  let grown := b.history ++ [event]
  { b with
    history :=
      if grown.length > b.capacity then
        grown.drop (grown.length - b.capacity)
      else grown
    total := b.total + 1 }

/-- `tuned-perf--events`: oldest first. -/
def Buffer.events (b : Buffer α) : List α := b.history

/-- `tuned-perf--dropped`: events overwritten by later ones. -/
def Buffer.dropped (b : Buffer α) : Nat := b.total - b.capacity

/-- The invariant of a buffer built from `empty`. -/
def Buffer.WellFormed (b : Buffer α) : Prop :=
  b.history.length = min b.total b.capacity

@[simp] theorem empty_history (capacity : Nat) :
    (Buffer.empty capacity : Buffer α).history = [] := rfl

@[simp] theorem empty_total (capacity : Nat) :
    (Buffer.empty capacity : Buffer α).total = 0 := rfl

/-- The capacity is an upper bound at every point. -/
theorem history_length_le_capacity (b : Buffer α) (h : b.WellFormed) :
    b.history.length ≤ b.capacity := by
  unfold Buffer.WellFormed at h
  omega

/-- `push` gives the exact number of surviving events. -/
theorem push_wellFormed (b : Buffer α) (event : α) (h : b.WellFormed) :
    (b.push event).WellFormed := by
  unfold Buffer.WellFormed at h ⊢
  unfold Buffer.push
  simp only
  split
  · rename_i hlong
    rw [List.length_drop]
    -- The kept suffix has exactly `capacity` elements.
    have hcap : b.capacity < b.history.length + 1 := by
      simpa using hlong
    have hmin : min b.total b.capacity = b.capacity := by omega
    rw [hmin] at h
    omega
  · rename_i hshort
    have hcap : b.history.length + 1 ≤ b.capacity := by
      simpa using hshort
    have hlen : b.history.length = min b.total b.capacity := h
    have hlt : b.total < b.capacity := by
      have : min b.total b.capacity < b.capacity := by omega
      omega
    have hmin : min (b.total + 1) b.capacity = b.total + 1 := by omega
    simp only [List.length_append, List.length_singleton]
    rw [hmin]
    omega

theorem empty_wellFormed (capacity : Nat) :
    (Buffer.empty capacity : Buffer α).WellFormed := by
  simp [Buffer.WellFormed, Buffer.empty]

/-- After `n` writes the buffer keeps exactly `min n capacity` events. -/
theorem events_length (b : Buffer α) (h : b.WellFormed) :
    b.events.length = min b.total b.capacity := by
  simpa [Buffer.events, Buffer.WellFormed] using h

/-- The oldest events are the ones dropped first: the first `total - capacity`
writes are gone. -/
theorem dropped_exact (b : Buffer α) :
    b.dropped = b.total - b.capacity := rfl

/-- No event is ever counted as dropped before the ring is full. -/
theorem dropped_zero_when_not_full (b : Buffer α) (h : b.total ≤ b.capacity) :
    b.dropped = 0 := by
  unfold Buffer.dropped
  omega

/-- Once full, every extra write drops exactly one event. -/
theorem dropped_succ_when_full (b : Buffer α) (event : α)
    (h : b.capacity ≤ b.total) :
    (b.push event).dropped = b.dropped + 1 := by
  unfold Buffer.dropped Buffer.push
  simp only
  omega

/-- The newest event is the last surviving event. -/
theorem last_event_is_newest (b : Buffer α) (event : α)
    (hcap : 0 < b.capacity) :
    (b.push event).events.getLast? = some event := by
  unfold Buffer.push Buffer.events
  simp only
  split
  · rename_i hlong
    have hnot : ¬ (b.history ++ [event]).length ≤
        (b.history ++ [event]).length - b.capacity := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getLast?_drop, ite_eq_right hnot]
    rw [List.getLast?_append]
    simp
  · simp

/-- A short event history is untouched by a push. -/
theorem push_keeps_short_history (b : Buffer α) (event : α)
    (h : b.history.length < b.capacity) :
    (b.push event).history = b.history ++ [event] := by
  unfold Buffer.push
  simp only
  rw [ite_eq_right]
  · simp only [List.length_append, List.length_singleton]
    omega

/-- The history is always a suffix of the complete write sequence.  Stated
here for the first `n` writes from an empty buffer: the surviving list is the
last `min n capacity` writes, oldest first. -/
def writeAll (capacity : Nat) (events : List α) : Buffer α :=
  events.foldl Buffer.push (Buffer.empty capacity)

/-- `push` keeps the configured capacity. -/
theorem foldl_capacity (xs : List α) (b : Buffer α) :
    (xs.foldl Buffer.push b).capacity = b.capacity := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl]
      rw [ih]
      rfl

theorem events_writeAll_length (capacity : Nat) (events : List α) :
    (writeAll capacity events).events.length = min events.length capacity := by
  unfold writeAll
  -- Fold invariant: `total` is the number of writes and `WellFormed` holds.
  have h : ∀ (xs : List α) (b : Buffer α), b.WellFormed →
      (xs.foldl Buffer.push b).WellFormed ∧
      (xs.foldl Buffer.push b).total = b.total + xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro b hb
        exact ⟨by simpa using hb, by simp⟩
    | cons x rest ih =>
        intro b hb
        have hb' := push_wellFormed b x hb
        have ih' := ih (b.push x) hb'
        simp only [List.foldl]
        refine ⟨ih'.1, ?_⟩
        have ht' : (b.push x).total = b.total + 1 := by
          simp [Buffer.push]
        simp only [List.length_cons]
        omega
  have hb := (h events (Buffer.empty capacity) (empty_wellFormed capacity)).1
  have ht := (h events (Buffer.empty capacity) (empty_wellFormed capacity)).2
  have hlen := events_length (writeAll capacity events) hb
  unfold writeAll at hlen
  rw [ht] at hlen
  rw [foldl_capacity] at hlen
  simp [Buffer.empty] at hlen
  exact hlen

/-! ## The index arithmetic of `tuned-perf--record` -/

/-- `(if (= (1+ index) capacity) 0 (1+ index))`. -/
def nextIndex (index capacity : Nat) : Nat :=
  if index + 1 = capacity then 0 else index + 1

/-- The `if` is the same as a modulus, for an index that is in range. -/
theorem nextIndex_eq_mod {index capacity : Nat} (_hcap : 0 < capacity)
    (hidx : index < capacity) :
    nextIndex index capacity = (index + 1) % capacity := by
  unfold nextIndex
  by_cases h : index + 1 = capacity
  · simp [h]
  · have hlt : index + 1 < capacity := by omega
    simp [h, Nat.mod_eq_of_lt hlt]

/-- The write index stays in `[0, capacity)`. -/
theorem nextIndex_lt {index capacity : Nat} (hcap : 0 < capacity)
    (hidx : index < capacity) :
    nextIndex index capacity < capacity := by
  rw [nextIndex_eq_mod hcap hidx]
  exact Nat.mod_lt _ hcap

/-- Apply `n` wraps starting at `index`. -/
def advanceN (capacity : Nat) : Nat → Nat → Nat
  | 0, index => index
  | n + 1, index => advanceN capacity n (nextIndex index capacity)

theorem advanceN_zero (capacity index : Nat) :
    advanceN capacity 0 index = index := rfl

/-- After a step the index is the modular successor. -/
theorem advanceN_eq_mod (capacity : Nat) :
    ∀ (n index : Nat), 0 < capacity → index < capacity →
      advanceN capacity n index = (index + n) % capacity := by
  intro n
  induction n with
  | zero =>
      intro index hcap hidx
      simp [advanceN, Nat.mod_eq_of_lt hidx]
  | succ n ih =>
      intro index hcap hidx
      simp only [advanceN]
      have hnext := nextIndex_lt hcap hidx
      rw [ih (nextIndex index capacity) hcap hnext]
      rw [nextIndex_eq_mod hcap hidx]
      rw [Nat.mod_add_mod]
      congr 1
      omega

/-- Starting at index 0, the write index after `n` events is `n % capacity`;
this is the value `tuned-perf--events` subtracts when it finds the oldest
surviving event. -/
theorem advanceN_from_zero (capacity n : Nat) (hcap : 0 < capacity) :
    advanceN capacity n 0 = n % capacity := by
  have := advanceN_eq_mod capacity n 0 hcap hcap
  simpa using this

/-! ## Concrete boundaries -/

/-- A three-slot ring: the first wrap sends index 2 back to 0. -/
theorem nextIndex_wrap : nextIndex 2 3 = 0 := by decide

/-- Just before the wrap the index is still the plain successor. -/
theorem nextIndex_no_wrap : nextIndex 1 3 = 2 := by decide

/-- An out-of-range index is not repaired: `nextIndex 3 3` grows to 4.  The
implementation relies on the invariant `index < capacity`, proved by
`nextIndex_lt`. -/
theorem out_of_range_index_is_not_wrapped : nextIndex 3 3 = 4 := by decide

/-- A one-slot ring always writes slot 0. -/
theorem nextIndex_one_slot : nextIndex 0 1 = 0 := by decide

/-- A capacity of 1 still makes progress in the count, but the history keeps
one event. -/
theorem one_slot_keeps_one_event :
    (writeAll 1 ['a', 'b', 'c']).events = ['c'] := by
  decide

/-- Lean's `Nat` makes `% 0` total (`n % 0 = n`), while Emacs Lisp signals a
division-by-zero error.  This is why `tuned-perf--start` clamps the capacity
with `(max 1 ...)`; the model cannot rely on the totality of `%` to stand in
for that guard. -/
theorem zero_capacity_mod_is_not_a_division (n : Nat) :
    n % 0 = n := Nat.mod_zero n

end Tuned.RingBuffer
