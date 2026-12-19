import LeanElc.Semantics.Outcome

namespace LeanElc

/-! Pure helpers for non-local exit and dynamic binding.  The transition
that invokes cleanup frames lives in `Step.lean`. -/

/-- Structural equality used by `eq` in the model, including the fixnum rule.
For bignums either answer is permitted by the specification; we choose
numeric equality and differential tests avoid depending on it. -/
def valEq (a b : Val) : Bool :=
  match a, b with
  | .sym x, .sym y => x == y
  | .ref p, .ref q => p == q
  | .int x, .int y =>
      if isFixnum x && isFixnum y then x == y else x == y
  | .float x, .float y => x == y
  | _, _ => false

/-- Read a proper list of values from the heap. -/
def listElems? (h : Heap) (v : Val) : Option (List Val) :=
  let rec go (fuel : Nat) (cur : Val) (acc : List Val) : Option (List Val) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match cur with
        | .sym 0 => some acc.reverse
        | .ref p =>
            match h[p]? with
            | some (.cons car cdr) => go fuel cdr (car :: acc)
            | _ => none
        | _ => none
  go 100000 v []

/-- Parent condition names for Emacs error symbols. -/
def conditionParents (name : String) : List String :=
  match name with
  | "error" => []
  | "arith-error" => ["error"]
  | "wrong-type-argument" => ["error"]
  | "wrong-number-of-arguments" => ["error"]
  | "void-function" => ["error"]
  | "void-variable" => ["error"]
  | "args-out-of-range" => ["error"]
  | "wrong-length-argument" => ["error"]
  | "excessive-lisp-nesting" => ["error"]
  | "invalid-function" => ["error"]
  | "setting-constant" => ["error"]
  | _ => ["error"]

/-- Does signal symbol `sym` satisfy condition name `condName`? -/
def conditionMatches (condName symName : String) : Bool :=
  let rec go (fuel : Nat) (n : String) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
        if n == condName then true
        else if (conditionParents n).any (fun p => go fuel p) then true
        else false
  -- walk the condition's ancestors and check whether `condName` appears
  let rec walk (fuel : Nat) (n : String) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
        if n == condName then true
        else (conditionParents n).any (fun p => walk fuel p)
  walk 16 symName

/-- Check whether a condition-case clause list matches a signal symbol. -/
def condListMatches (σ : State) (conds sym : Val) : Bool :=
  match sym, listElems? σ.heap conds with
  | .sym sid, some cs =>
      match σ.syms.name? sid with
      | some symName =>
          cs.any (fun c =>
            match c with
            | .sym cid =>
                match σ.syms.name? cid with
                | some cname => conditionMatches cname symName
                | none => false
            | _ => false)
      | none => false
  | _, _ => false

/-- Emacs `catch` compares tags with `eq`. -/
def catchTagMatches (tag ev : Val) : Bool := valEq tag ev

/-- Restore a symbol's global value cell on unwinding a dynamic binding. -/
def restoreBind (σ : State) (sym : SymId) (old : Option Val) : State :=
  { σ with syms := σ.syms.setValue sym old }

end LeanElc
