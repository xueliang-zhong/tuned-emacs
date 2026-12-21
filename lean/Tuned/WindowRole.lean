/-!
# `tuned-windows-buffer-role`: what a buffer is to the window policy

`tuned-windows--tools` lists the tools as (ROLE MODES NAME-REGEXP).  The first
tool whose mode the buffer derives from, or whose name it has, gives the role;
a buffer that is no tool is `source`, `special`, or named by its major mode.

A buffer is given by its major mode and the modes that one derives from
(`modes`, the major mode first), its name, and whether it visits a file.
-/

namespace Tuned.WindowRole

inductive NameTest where
  | exact (name : String)
  | startsWith (start : String)

def NameTest.holds (name : String) : NameTest → Bool
  | .exact s => name == s
  | .startsWith s => name.startsWith s

structure Tool where
  role : String
  modes : List String
  names : List NameTest

structure Buffer where
  modes : List String
  name : String
  file : Bool

def Tool.hasMode (b : Buffer) (t : Tool) : Bool := t.modes.any b.modes.contains

def Tool.owns (b : Buffer) (t : Tool) : Bool :=
  t.hasMode b || t.names.any (·.holds b.name)

def tools : List Tool := [
  ⟨"tagbar", ["tuned-tagbar-mode"], [.exact "*Tagbar*"]⟩,
  ⟨"git-status", ["tuned-git-status-mode"], [.startsWith "*git-status:"]⟩,
  ⟨"git-show", ["tuned-git-show-mode"], [.startsWith "*git-show"]⟩,
  ⟨"preview", ["tuned-dired-preview-mode"], [.startsWith "*tuned-dired-preview"]⟩,
  ⟨"dired", ["tuned-dired-mode", "dired-mode"], [.startsWith "*tuned-dired:"]⟩,
  ⟨"eshell", ["eshell-mode"], [.startsWith "*eshell"]⟩,
  ⟨"lookup", ["tuned-lookup-mode"], [.startsWith "*lookup: "]⟩,
  ⟨"help", ["help-mode"], [.exact "*Help*"]⟩,
  ⟨"messages", ["messages-buffer-mode"], [.exact "*Messages*"]⟩,
  ⟨"jobs", ["tuned-jobs-mode", "tuned-jobs-log-mode"],
    [.startsWith "*Tuned Jobs*", .startsWith "*tuned-jobs:",
     .startsWith " *tuned-jobs:"]⟩,
  ⟨"monitor", ["tuned-native-compile-mode", "tuned-package-install-mode"],
    [.startsWith "*tuned-async-compile*", .startsWith "*tuned-package-install*"]⟩,
  ⟨"quickfix", [], [.startsWith "*quickfix"]⟩,
  ⟨"home", ["tuned-home-mode"], [.exact "*Tuned Emacs*"]⟩]

/-- `tuned-windows-source-buffer-p`. -/
def isSource (ts : List Tool) (b : Buffer) : Bool :=
  !b.modes.contains "special-mode" && !ts.any (·.hasMode b) &&
    (b.file || b.modes.head? == some "lisp-interaction-mode" ||
      ["prog-mode", "text-mode", "conf-mode"].any b.modes.contains)

def role (ts : List Tool) (b : Buffer) : String :=
  match ts.find? (·.owns b) with
  | some t => t.role
  | none =>
      if isSource ts b then "source"
      else if b.modes.contains "special-mode" then "special"
      else b.modes.headD ""

/-- **The first tool wins**: the tools before it in the table do not own the
buffer. -/
theorem role_of_first (b : Buffer) (before after : List Tool) (t : Tool)
    (hb : ∀ s ∈ before, s.owns b = false) (ht : t.owns b = true) :
    role (before ++ t :: after) b = t.role := by
  have none : before.find? (·.owns b) = none := by
    simpa [List.find?_eq_none] using hb
  simp [role, List.find?_append, none, ht]

/-- **A file does not make a tool an editing buffer**: what is in a tool's
mode is never a source buffer, whatever it visits. -/
theorem tool_mode_not_source (ts : List Tool) (b : Buffer) (t : Tool)
    (ht : t ∈ ts) (h : t.hasMode b = true) : isSource ts b = false := by
  have : ts.any (·.hasMode b) = true := List.any_eq_true.2 ⟨t, ht, h⟩
  simp [isSource, this]

/-- No tool is called `source`, so the role is only given to a buffer that
`tuned-windows-source-buffer-p` accepts. -/
theorem source_is_source (b : Buffer) (hm : b.modes.head? ≠ some "source")
    (h : role tools b = "source") : isSource tools b = true := by
  unfold role at h
  split at h
  · next t found =>
    have mem := List.mem_of_find?_eq_some found
    have : ∀ t ∈ tools, t.role ≠ "source" := by decide
    exact absurd h (this t mem)
  · split at h
    · assumption
    · split at h
      · exact absurd h (by decide)
      · cases hh : b.modes with
        | nil => rw [hh] at h; exact absurd h (by decide)
        | cons m rest => simp [hh] at h hm; exact absurd h hm

end Tuned.WindowRole
