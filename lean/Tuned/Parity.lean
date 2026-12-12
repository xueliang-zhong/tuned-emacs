/-
# `tuned-parity-check`: two configurations behave the same

A configuration is a table from a place (context and key) to what the key
does there; a place it does not list is unbound, `-`.  `unexplained` is what
`tuned-parity-check` reports as differing, `stale` the allowed differences
that nothing needs.
-/

namespace Tuned.Parity

abbrev Place := String × String
abbrev Table := List (Place × String)

/-- What the first entry for `p` says, else unbound. -/
def look (t : Table) (p : Place) : String :=
  match t.find? (fun e => e.1 == p) with
  | some e => e.2
  | none => "-"

def places (a b : Table) : List Place := (a ++ b).map (·.1)

def unexplained (a b : Table) (allowed : List (String × String)) : List Place :=
  (places a b).filter fun p =>
    look a p != look b p && !allowed.contains (look a p, look b p)

def stale (a b : Table) (allowed : List (String × String)) :
    List (String × String) :=
  allowed.filter fun d =>
    !(places a b).any fun p =>
      look a p != look b p && (look a p, look b p) == d

theorem look_unlisted {t : Table} {p : Place} (h : p ∉ t.map (·.1)) :
    look t p = "-" := by
  unfold look
  have : t.find? (fun e => e.1 == p) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [beq_iff_eq]
    intro heq
    exact h (List.mem_map.mpr ⟨e, he, heq⟩)
  rw [this]

theorem outside_both {a b : Table} {p : Place} (h : p ∉ places a b) :
    look a p = look b p := by
  unfold places at h
  rw [List.map_append, List.mem_append, not_or] at h
  rw [look_unlisted h.1, look_unlisted h.2]

/-- **No unexplained place means every place agrees or is an allowed
difference**: every place there is, not only the listed ones. -/
theorem unexplained_nil_iff (a b : Table) (allowed : List (String × String)) :
    unexplained a b allowed = [] ↔
      ∀ p, look a p = look b p ∨ (look a p, look b p) ∈ allowed := by
  unfold unexplained
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ places a b
    · have := h p hp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not, not_and,
        Classical.not_not] at this
      by_cases e : look a p = look b p
      · exact Or.inl e
      · exact Or.inr (this e)
    · exact Or.inl (outside_both hp)
  · intro h p _
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, not_and, Classical.not_not]
    intro hne
    rcases h p with e | m
    · exact absurd e hne
    · exact m

/-- **With nothing allowed, the check passes exactly for equal behaviour.** -/
theorem equivalent_iff (a b : Table) :
    unexplained a b [] = [] ↔ ∀ p, look a p = look b p := by
  rw [unexplained_nil_iff]
  simp

/-- **No stale entry means every allowed difference really occurs**, so the
list cannot keep an excuse that is no longer true. -/
theorem stale_nil_iff (a b : Table) (allowed : List (String × String)) :
    stale a b allowed = [] ↔
      ∀ d ∈ allowed, ∃ p, look a p ≠ look b p ∧ (look a p, look b p) = d := by
  unfold stale
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h d hd
    have := h d hd
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    obtain ⟨p, _, hp⟩ := this
    exact ⟨p, hp⟩
  · intro h d hd
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    obtain ⟨p, hne, heq⟩ := h d hd
    refine ⟨p, ?_, hne, heq⟩
    by_cases hp : p ∈ places a b
    · exact hp
    · exact absurd (outside_both hp) hne

end Tuned.Parity
