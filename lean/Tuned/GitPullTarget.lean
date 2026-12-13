/-
# Where `F` and `p` go

Spec for a pull menu shaped like the push menu: `p` the push remote, `u` the
upstream, `e` a remote and branch chosen now.

A ref name is its list of `/`-separated parts.  The truth is git's own
configuration (`branch.<name>.remote` and `.merge`), not the text after `## `
in `git status`.  `tuned-git-status--upstream-parts` used to cut that text at its
first `/`, which is wrong for a local upstream: see `split_is_wrong`.
-/

namespace Tuned.GitPullTarget

abbrev Ref := List String

structure Config where
  branch : Ref
  /-- `branch.<name>.remote`; `"."` is this repository. -/
  remote : Option String
  /-- `branch.<name>.merge`, without `refs/heads/`. -/
  merge : Option Ref
  pushRemote : Option String
  pushDefault : Option String

/-- What `git status --branch` prints as the upstream. -/
def display (c : Config) : Option Ref :=
  match c.remote, c.merge with
  | some r, some m => some (if r = "." then m else r :: m)
  | _, _ => none

/-- The rule the Lisp had. -/
def splitParts : Ref → Option (String × Ref)
  | r :: b :: rest => some (r, b :: rest)
  | _ => none

def upstream (c : Config) : Option (String × Ref) :=
  match c.remote, c.merge with
  | some r, some m => some (r, m)
  | _, _ => none

/-- A local upstream `topic/base` is taken for branch `base` on a remote
`topic`: `p u` would push there. -/
theorem split_is_wrong :
    let c : Config := ⟨["work"], some ".", some ["topic", "base"], none, none⟩
    (display c).bind splitParts = some ("topic", ["base"]) ∧
      upstream c = some (".", ["topic", "base"]) := by
  decide

/-- With a real remote whose name has no `/`, the cut is right. -/
theorem split_right_for_a_remote (c : Config) (r : String) (b : String) (bs : Ref)
    (hr : c.remote = some r) (hm : c.merge = some (b :: bs)) (hdot : r ≠ ".") :
    (display c).bind splitParts = upstream c := by
  simp [display, upstream, splitParts, hr, hm, hdot]

inductive Choice where
  | pushRemote
  | upstream
  | elsewhere (remote : String) (branch : Ref)

structure Pull where
  ffOnly : Bool
  remote : String
  source : Ref
deriving DecidableEq, Repr

/-- The same order git uses, and the push menu already offers. -/
def pushRemoteOf (c : Config) : Option String :=
  c.pushRemote <|> c.pushDefault <|> c.remote

/-- `none` is a `user-error`: no queue entry, no git process. -/
def pull (c : Config) : Choice → Option Pull
  | .pushRemote => (pushRemoteOf c).map fun r => ⟨true, r, c.branch⟩
  | .upstream => (upstream c).map fun (r, m) => ⟨true, r, m⟩
  | .elsewhere r b => if b = [] then none else some ⟨true, r, b⟩

/-- No choice in the menu can create a merge commit. -/
theorem always_fast_forward (c : Config) (ch : Choice) (p : Pull)
    (h : pull c ch = some p) : p.ffOnly = true := by
  cases ch with
  | pushRemote =>
      obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | upstream =>
      obtain ⟨⟨r, m⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | elsewhere r b =>
      simp only [pull] at h
      split at h
      · cases h
      · cases h; rfl

/-- `F u` pulls exactly what git has configured, and nothing without it. -/
theorem upstream_is_the_configured_one (c : Config) (p : Pull)
    (h : pull c .upstream = some p) : upstream c = some (p.remote, p.source) := by
  obtain ⟨⟨r, m⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hu

/-- A missing upstream never falls back to some other source. -/
theorem no_silent_fallback (c : Config) (h : upstream c = none) :
    pull c .upstream = none := by
  simp [pull, h]

end Tuned.GitPullTarget
