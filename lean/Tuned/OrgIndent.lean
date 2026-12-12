/-
# The `tuned-org-indent` wrap cache

`tuned-org-indent--text-wrap` builds the `wrap-linePrefix` string for a text
line of a given level and indentation.  The pure string is

```elisp
(concat (aref org-indent--text-line-linePrefixes level)
        (make-string indentation ?\s))
```

and a cache keyed by `(level, indentation)` returns it:

```elisp
(let ((row (aref tuned-org-indent--text-wraps level)))
  (unless row
    (setq row (make-vector tuned-org-indent--wrap-columns nil))
    (aset tuned-org-indent--text-wraps level row))
  (or (aref row indentation)
      (aset row indentation
            (tuned-org-indent--make-wrap
             (aref org-indent--text-line-linePrefixes level)
             (make-string indentation ?\s)))))
```

Indentation at or above `tuned-org-indent--wrap-columns` (160) bypasses the
cache.  The model proves the two properties that make the optimization safe:

* a cache hit returns exactly the string the pure computation would return;
* inserting a cache entry preserves that agreement for every other key.

The cache is a function `Nat → Nat → Option (List Char)`, so the proof is
independent of the vector/row representation.
-/

namespace Tuned.OrgIndent

/-- `(concat line (make-string indentation ?\s))`. -/
def wrapText (line : List Char) (indentation : Nat) : List Char :=
  line ++ List.replicate indentation ' '

/-- Every cache entry agrees with the pure computation for its key. -/
def CacheAgrees (cache : Nat → Nat → Option (List Char))
    (linePrefix : Nat → List Char) : Prop :=
  ∀ level indentation line,
    cache level indentation = some line →
      line = wrapText (linePrefix level) indentation

/-- The indentation at which `tuned-org-indent--text-wrap` stops caching. -/
def wrapColumns : Nat := 160

/-- Look up `(level, indentation)`, filling the cache on a miss.  This is the
`(or (aref row indentation) (aset row ...))` branch. -/
def cachedWrap (cache : Nat → Nat → Option (List Char))
    (linePrefix : Nat → List Char) (level indentation : Nat) :
    List Char × (Nat → Nat → Option (List Char)) :=
  match cache level indentation with
  | some line => (line, cache)
  | none =>
      let line := wrapText (linePrefix level) indentation
      (line, fun l i =>
        if l = level ∧ i = indentation then some line else cache l i)

/-- A cache hit is the pure string. -/
theorem cachedWrap_hit {cache : Nat → Nat → Option (List Char)}
    {linePrefix : Nat → List Char} {level indentation : Nat} {line : List Char}
    (hInv : CacheAgrees cache linePrefix)
    (hHit : cache level indentation = some line) :
    (cachedWrap cache linePrefix level indentation).1 =
      wrapText (linePrefix level) indentation := by
  unfold cachedWrap
  rw [hHit]
  exact hInv level indentation line hHit

/-- A miss inserts the pure string, and the cache still agrees everywhere. -/
theorem cachedWrap_miss {cache : Nat → Nat → Option (List Char)}
    {linePrefix : Nat → List Char} {level indentation : Nat}
    (hInv : CacheAgrees cache linePrefix)
    (hMiss : cache level indentation = none) :
    (cachedWrap cache linePrefix level indentation).1 =
        wrapText (linePrefix level) indentation ∧
      CacheAgrees (cachedWrap cache linePrefix level indentation).2 linePrefix := by
  unfold cachedWrap
  rw [hMiss]
  constructor
  · rfl
  · intro l i line hEntry
    -- The new entry hits only its own key; every other key is the old cache.
    by_cases hkey : l = level ∧ i = indentation
    · rcases hkey with ⟨rfl, rfl⟩
      simpa [eq_comm] using hEntry
    · simp [hkey] at hEntry
      exact hInv l i line hEntry

/-- `tuned-org-indent--text-wrap` in full: cache below 160, compute above. -/
def wrapEntry (cache : Nat → Nat → Option (List Char))
    (linePrefix : Nat → List Char) (level indentation : Nat) :
    List Char × (Nat → Nat → Option (List Char)) :=
  if indentation < wrapColumns then
    cachedWrap cache linePrefix level indentation
  else
    (wrapText (linePrefix level) indentation, cache)

/-- The wrap is always the pure string, whether it came from the cache, was
just inserted, or bypassed the cache at a large indentation. -/
theorem wrapEntry_correct {cache : Nat → Nat → Option (List Char)}
    {linePrefix : Nat → List Char} {level indentation : Nat}
    (hInv : CacheAgrees cache linePrefix) :
    (wrapEntry cache linePrefix level indentation).1 =
        wrapText (linePrefix level) indentation ∧
      CacheAgrees (wrapEntry cache linePrefix level indentation).2 linePrefix := by
  unfold wrapEntry
  by_cases h : indentation < wrapColumns
  · simp only [h, ite_true]
    cases hlook : cache level indentation with
    | some line =>
        have hpair : cachedWrap cache linePrefix level indentation = (line, cache) := by
          unfold cachedWrap
          rw [hlook]
        rw [hpair]
        exact ⟨hInv level indentation line hlook, hInv⟩
    | none =>
        exact cachedWrap_miss hInv hlook
  · simp only [h, ite_false]
    exact ⟨trivial, hInv⟩

/-- A cache built from nothing is empty and agrees vacuously. -/
def emptyCache : Nat → Nat → Option (List Char) := fun _ _ => none

theorem emptyCache_agrees (linePrefix : Nat → List Char) :
    CacheAgrees emptyCache linePrefix := by
  intro level indentation line h
  simp [emptyCache] at h

/-- Repeatedly building wraps keeps the cache correct. -/
theorem fold_wrapEntry_correct (keys : List (Nat × Nat))
    (linePrefix : Nat → List Char) :
    ∀ (cache : Nat → Nat → Option (List Char)),
      CacheAgrees cache linePrefix →
      CacheAgrees (keys.foldl
        (fun cache key =>
          (wrapEntry cache linePrefix key.1 key.2).2) cache) linePrefix := by
  induction keys with
  | nil =>
      intro cache hInv
      simpa using hInv
  | cons key rest ih =>
      intro cache hInv
      have hstep := (wrapEntry_correct (cache := cache) (linePrefix := linePrefix)
        (level := key.1) (indentation := key.2) hInv).2
      simpa using ih _ hstep

end Tuned.OrgIndent
