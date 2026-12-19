/-
# From a documentation page to the online reference manual

The Lisp is `../../lisp/tuned-lean-doc.el`.

A key on a documentation page opens the manual in the web browser, at the
entry under point.  The manual keeps one copy for each release,
`.../reference/4.36.0/`, and an index `xref.json` from a syntax kind to the
place that describes it.  The index is fetched once for a release, the first
time the key is pressed.

## Goals

* W1 The manual opened is that of the page's toolchain; `latest` is used only
  for a toolchain that is not a release.
* W2 A kind that is in the index opens at its own place.
* W3 A kind that is not opens the tactic reference for a tactic, and the
  front page otherwise.
* W4 A press is answered by exactly one page: at once, or when the index
  arrives or fails.  A later press replaces an earlier one that waits.
* W5 At most one download runs for a release, and none once it is here.
* W6 A failed download opens the front page and is tried again next time.
* W7 Whatever the index says, every address opened is inside the manual: a
  path that could climb out of it, with `..`, `%` or a backslash, is not
  used.  A starting address alone would not ensure this, since a browser
  resolves `..`.
* W8 A page shows, under each entry, the address the key opens, so the key
  need not be known; `RET` or a click on it does what the key does.  Before
  the index is here the page shows the manual's front page.  The address
  shown is never a lie: a press opens it, or, while the index is being
  fetched, an address that starts with it, and a page drawn earlier, before
  the index came, still shows the start of what the key opens now.
-/

namespace Tuned.LeanDocWeb

/-- `none` is a toolchain that is not a release: a nightly or a local one. -/
abbrev Release := Option String

structure Target where
  release : Release
  kind : String
  tactic : Bool
  deriving DecidableEq

def site : String := "https://lean-lang.org/doc/reference/"

def root (r : Release) : String := site ++ r.getD "latest" ++ "/"

/-- There are two dots in a row. -/
def dots : List Char → Bool
  | '.' :: '.' :: _ => true
  | _ :: rest => dots rest
  | [] => false

/-- The path of a place, before its `#`, stays where it starts. -/
def safe (place : String) : Bool :=
  let path := place.toList.takeWhile (· != '#')
  !dots path && !path.contains '%' && !path.contains '\\'

-- `index r k`: the place of `k` in the manual of `r`, relative to its root.
variable (index : Release → String → Option String)

def url (t : Target) : String :=
  root t.release ++
    match (index t.release t.kind).filter safe with
    | some place => place
    | none => if t.tactic then "Tactic-Proofs/Tactic-Reference/" else ""

structure State where
  cached : List Release
  fetching : List Release
  waiting : Option Target
  opened : List String -- newest first

def init : State := ⟨[], [], none, []⟩

inductive Event
  | press (t : Target)
  | arrived (r : Release)
  | failed (r : Release)

def step (s : State) : Event → State
  | .press t =>
      if t.release ∈ s.cached then
        { s with waiting := none, opened := url index t :: s.opened }
      else
        { s with waiting := some t,
                 fetching := if t.release ∈ s.fetching then s.fetching
                             else t.release :: s.fetching }
  | .arrived r =>
      if r ∈ s.fetching then
        let s' := { s with cached := r :: s.cached, fetching := s.fetching.erase r }
        match s.waiting with
        | some t =>
            if t.release = r then
              { s' with waiting := none, opened := url index t :: s.opened }
            else s'
        | none => s'
      else s
  | .failed r =>
      if r ∈ s.fetching then
        let s' := { s with fetching := s.fetching.erase r }
        match s.waiting with
        | some t =>
            if t.release = r then
              { s' with waiting := none, opened := root r :: s.opened }
            else s'
        | none => s'
      else s

def run (es : List Event) : State := es.foldl (step index) init

/-- **W1**: every address starts with the manual of the release. -/
theorem url_starts_at_the_manual (t : Target) :
    ∃ rest, url index t = root t.release ++ rest := ⟨_, rfl⟩

/-- **W7**: what follows the manual's address is a safe place or one of the
two chapters written here. -/
theorem only_safe_places (t : Target) :
    (∃ place, index t.release t.kind = some place ∧ safe place = true ∧
        url index t = root t.release ++ place) ∨
      url index t = root t.release ++ "Tactic-Proofs/Tactic-Reference/" ∨
      url index t = root t.release ++ "" := by
  cases h : (index t.release t.kind).filter safe with
  | some place =>
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
      exact .inl ⟨place, h1, h2, by simp [url, h]⟩
  | none =>
      cases ht : t.tactic
      · exact .inr (.inr (by simp [url, h, ht]))
      · exact .inr (.inl (by simp [url, h, ht]))

example : safe "../../x" = false := by decide
example : safe "%2e%2e/x" = false := by decide
example : safe "Tactic-Proofs/Tactic-Reference/#simp" = true := by decide
example : safe "The--mvcgen--tactic/#a..b" = true := by decide

/-- **W2.** -/
theorem known_kind_opens_its_place (t : Target) (place : String)
    (h : index t.release t.kind = some place) (hs : safe place = true) :
    url index t = root t.release ++ place := by
  simp [url, h, Option.filter, hs]

/-- **W3.** -/
theorem unknown_kind_opens_a_chapter (t : Target)
    (h : (index t.release t.kind).filter safe = none) :
    url index t =
      root t.release ++
        (if t.tactic then "Tactic-Proofs/Tactic-Reference/" else "") := by
  simp [url, h]

/-- **W4**, at once. -/
theorem press_when_here (s : State) (t : Target) (h : t.release ∈ s.cached) :
    (step index s (.press t)).opened = url index t :: s.opened := by
  simp [step, h]

/-- **W4**, after the download. -/
theorem press_then_arrived (s : State) (t : Target) (h : t.release ∉ s.cached) :
    let s' := step index (step index s (.press t)) (.arrived t.release)
    s'.opened = url index t :: s.opened ∧ s'.waiting = none := by
  have hf : t.release ∈ (step index s (.press t)).fetching := by
    simp only [step, h, ite_false]; split <;> simp_all
  have hw : (step index s (.press t)).waiting = some t := by simp [step, h]
  have ho : (step index s (.press t)).opened = s.opened := by simp [step, h]
  generalize step index s (.press t) = m at hf hw ho
  simp [step, hf, hw, ho]

/-- **W6.** -/
theorem press_then_failed (s : State) (t : Target) (h : t.release ∉ s.cached) :
    let s' := step index (step index s (.press t)) (.failed t.release)
    s'.opened = root t.release :: s.opened ∧ s'.cached = s.cached := by
  have hf : t.release ∈ (step index s (.press t)).fetching := by
    simp only [step, h, ite_false]; split <;> simp_all
  have hw : (step index s (.press t)).waiting = some t := by simp [step, h]
  have ho : (step index s (.press t)).opened = s.opened := by simp [step, h]
  have hc : (step index s (.press t)).cached = s.cached := by simp [step, h]
  generalize step index s (.press t) = m at hf hw ho hc
  simp [step, hf, hw, ho, hc]

structure Ok (s : State) : Prop where
  one : s.fetching.Nodup
  -- nothing is fetched that is here
  apart : ∀ r ∈ s.fetching, r ∉ s.cached
  -- a press that waits has its download running
  served : ∀ t, s.waiting = some t → t.release ∈ s.fetching

theorem step_ok (s : State) (e : Event) (h : Ok s) : Ok (step index s e) := by
  obtain ⟨h1, h2, h3⟩ := h
  have others : ∀ r x, x ∈ s.fetching.erase r → x ∉ r :: s.cached := by
    intro r x hx
    rw [h1.mem_erase_iff] at hx
    simp only [List.mem_cons, not_or]
    exact ⟨hx.1, h2 x hx.2⟩
  cases e with
  | press t =>
      simp only [step]
      split
      · exact ⟨h1, h2, by simp⟩
      · rename_i hc
        by_cases hf : t.release ∈ s.fetching
        · simp only [hf, ite_true]
          exact ⟨h1, h2, by intro u hu; simp at hu; subst hu; exact hf⟩
        · simp only [hf, ite_false]
          refine ⟨List.nodup_cons.mpr ⟨hf, h1⟩, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hc
            · exact h2 r hr
          · intro u hu; simp at hu; subst hu; simp
  | arrived r =>
      simp only [step]
      split
      · cases hw : s.waiting with
        | none => exact ⟨h1.erase _, others r, by simp⟩
        | some t =>
            dsimp only
            split
            · exact ⟨h1.erase _, others r, by simp⟩
            · rename_i hne
              refine ⟨h1.erase _, others r, ?_⟩
              intro u hu
              simp at hu; subst hu
              exact (h1.mem_erase_iff).mpr ⟨hne, h3 _ hw⟩
      · exact ⟨h1, h2, h3⟩
  | failed r =>
      have left : ∀ x ∈ s.fetching.erase r, x ∉ s.cached :=
        fun x hx => h2 x (List.mem_of_mem_erase hx)
      simp only [step]
      split
      · cases hw : s.waiting with
        | none => exact ⟨h1.erase _, left, by simp⟩
        | some t =>
            dsimp only
            split
            · exact ⟨h1.erase _, left, by simp⟩
            · rename_i hne
              refine ⟨h1.erase _, left, ?_⟩
              intro u hu
              simp at hu; subst hu
              exact (h1.mem_erase_iff).mpr ⟨hne, h3 _ hw⟩
      · exact ⟨h1, h2, h3⟩

/-- **W5**, and no press is left without a download. -/
theorem run_ok (es : List Event) : Ok (run index es) := by
  have : ∀ s, Ok s → Ok (es.foldl (step index) s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun s h => ih _ (step_ok index s e h)
  exact this init ⟨by simp [init], by simp [init], by simp [init]⟩

/-! ## W8: the address shown on a page -/

/-- The address a page shows for `t`: the one a press opens when the index
is here, and the manual's front page before. -/
def shown (s : State) (t : Target) : String :=
  if t.release ∈ s.cached then url index t else root t.release

/-- **W8**: what is shown is the address of the entry or the front page, so
`only_safe_places` covers it too (`root r = root r ++ ""`). -/
theorem shown_is_url_or_root (s : State) (t : Target) :
    shown index s t = url index t ∨ shown index s t = root t.release := by
  unfold shown; split <;> simp

/-- **W8**: with the index here, a press opens exactly what is shown. -/
theorem press_opens_shown (s : State) (t : Target) (h : t.release ∈ s.cached) :
    (step index s (.press t)).opened = shown index s t :: s.opened := by
  simp [step, shown, h]

/-- **W8**: without the index, the answer to a press starts with what is
shown, whether the download arrives or fails. -/
theorem answer_extends_shown (s : State) (t : Target) (h : t.release ∉ s.cached) :
    (∃ rest, (step index (step index s (.press t)) (.arrived t.release)).opened =
        (shown index s t ++ rest) :: s.opened) ∧
      (step index (step index s (.press t)) (.failed t.release)).opened =
        shown index s t :: s.opened := by
  have hs : shown index s t = root t.release := by simp [shown, h]
  obtain ⟨rest, hu⟩ := url_starts_at_the_manual index t
  refine ⟨⟨rest, ?_⟩, ?_⟩
  · rw [(press_then_arrived index s t h).1, hs, hu]
  · rw [(press_then_failed index s t h).1, hs]

/-- No event forgets an index that is here. -/
theorem cached_grows (s : State) (e : Event) (r : Release) (h : r ∈ s.cached) :
    r ∈ (step index s e).cached := by
  cases e with
  | press t => simp only [step]; split <;> simpa
  | arrived r' =>
      simp only [step]
      split
      · split
        · split <;> simp [h]
        · simp [h]
      · exact h
  | failed r' =>
      simp only [step]
      split
      · split
        · split <;> simpa
        · simpa
      · exact h

theorem cached_grows_run (s : State) (es : List Event) (r : Release)
    (h : r ∈ s.cached) : r ∈ (es.foldl (step index) s).cached := by
  induction es generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih _ (cached_grows index s e r h)

/-- **W8**: a page is not drawn again when the index comes, so what it shows
must stay the start of what is shown, and opened, later. -/
theorem shown_stays_a_prefix (s : State) (es : List Event) (t : Target) :
    ∃ rest, shown index (es.foldl (step index) s) t = shown index s t ++ rest := by
  by_cases h : t.release ∈ s.cached
  · exact ⟨"", by simp [shown, h, cached_grows_run index s es _ h]⟩
  · have hs : shown index s t = root t.release := by simp [shown, h]
    rw [hs]
    unfold shown
    split
    · exact url_starts_at_the_manual index t
    · exact ⟨"", by simp⟩

end Tuned.LeanDocWeb
