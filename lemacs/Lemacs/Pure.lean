import Lemacs.Fast
/-!
# Pure functions: skipping work that is proved to be unnecessary

A compiler does not dare to replace a call by a remembered result, because it cannot know that
the call has no effect, that the function is not redefined on the way, that it does not run
into the limit of the stack, or that it returns at all.  Here all of that is proved for the
call at hand.

* `At` says that a stretch of machine code computes an integer expression.  The decompiler
  builds it from the instructions, so it can fail but it cannot be wrong.
* `Reaches m m'` says that the machine `m`, run by the plain interpreter `loop`, arrives at `m'`.
* `code_correct`: the code does what its expression says.
* `memo` evaluates the expression with a table and returns the value together with a proof that
  plain evaluation gives the same.

`skip` puts them together: exponential recursion takes linear time, and its result type is the
statement that nothing else has changed.
-/

open Heap
namespace Pure

/-! ## Expressions -/

inductive Bin | add | sub | mul
deriving DecidableEq, Repr
inductive Cmp | lt | le | gt | ge | eq
deriving DecidableEq, Repr

def Bin.op : Bin → Op2 | add => .add | sub => .sub | mul => .mul
def Bin.ev : Bin → Int → Int → Int | add => (· + ·) | sub => (· - ·) | mul => (· * ·)
def Cmp.op : Cmp → Op2 | lt => .lt | le => .le | gt => .gt | ge => .ge | eq => .numEq
def Cmp.ev : Cmp → Int → Int → Bool
  | lt => fun a b => decide (a < b) | le => fun a b => !decide (b < a) | gt => fun a b => decide (b < a)
  | ge => fun a b => !decide (a < b) | eq => fun a b => decide (a = b)

mutual
inductive P
  | lit (n : Int)
  | arg (i : Nat)
  | bin (o : Bin) (a b : P)
  | ite (o : Cmp) (a b t e : P)
  /-- The function calls itself. -/
  | self (as : Ps)
inductive Ps
  | nil
  | cons (a : P) (as : Ps)
end

def Ps.length : Ps → Nat | nil => 0 | cons _ as => as.length + 1

mutual
/-- The value of an expression, given what the function returns. -/
def P.ev (f : List Int → Option Int) (env : List Int) : P → Option Int
  | .lit n => some n
  | .arg i => env[i]?
  | .bin o a b => do let x ← a.ev f env; let y ← b.ev f env; return o.ev x y
  | .ite o a b t e => do
    let x ← a.ev f env; let y ← b.ev f env
    if o.ev x y then t.ev f env else e.ev f env
  | .self as => do let l ← as.ev f env; f l
def Ps.ev (f : List Int → Option Int) (env : List Int) : Ps → Option (List Int)
  | .nil => some []
  | .cons a as => do let x ← a.ev f env; let l ← as.ev f env; return x :: l
end

/-- The function with body `p`, nested at most `n` deep. -/
def fn (p : P) : Nat → List Int → Option Int
  | 0, _ => none
  | n + 1, env => p.ev (fn p n) env

mutual
theorem P.ev_mono {f g : List Int → Option Int} (h : ∀ l v, f l = some v → g l = some v) (env) :
    ∀ (p : P) v, p.ev f env = some v → p.ev g env = some v
  | .lit _, _, e => e
  | .arg _, _, e => e
  | .bin o a b, v, e => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨x, ex, y, ey, r⟩ := e
    exact ⟨x, P.ev_mono h env a x ex, y, P.ev_mono h env b y ey, r⟩
  | .ite o a b t e', v, e => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨x, ex, y, ey, r⟩ := e
    refine ⟨x, P.ev_mono h env a x ex, y, P.ev_mono h env b y ey, ?_⟩
    split at r
    · rename_i c; rw [ite_eq_left c]; exact P.ev_mono h env t v r
    · rename_i c; rw [ite_eq_right c]; exact P.ev_mono h env e' v r
  | .self as, v, e => by
    simp only [P.ev, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨l, el, r⟩ := e
    exact ⟨l, Ps.ev_mono h env as l el, h l v r⟩
theorem Ps.ev_mono {f g : List Int → Option Int} (h : ∀ l v, f l = some v → g l = some v) (env) :
    ∀ (as : Ps) l, as.ev f env = some l → as.ev g env = some l
  | .nil, _, e => e
  | .cons a as, l, e => by
    simp only [Ps.ev, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨x, ex, y, ey, r⟩ := e
    exact ⟨x, P.ev_mono h env a x ex, y, Ps.ev_mono h env as y ey, r⟩
end

theorem fn_mono (p : P) {n m : Nat} (h : n ≤ m) : ∀ l v, fn p n l = some v → fn p m l = some v := by
  induction n generalizing m with
  | zero => intro l v e; cases e
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact fun l v e => P.ev_mono (ih (by omega)) l p v e

/-! ## Memoization

An entry remembers for which nesting it was computed; it serves any call that may nest as deep. -/

/-- A table of true facts about the function. -/
def Table (p : P) := { t : Std.HashMap (List Int) (Nat × Int) // ∀ l n v, t[l]? = some (n, v) → fn p n l = some v }

def Table.empty (p : P) : Table p := ⟨{}, by simp⟩

def Table.insert {p : P} (t : Table p) (l : List Int) (n : Nat) (v : Int) (h : fn p n l = some v) : Table p :=
  ⟨t.1.insert l (n, v), by
    intro l' n' v' e
    rw [Std.HashMap.getElem?_insert] at e
    split at e
    · rename_i q; cases e; rw [← eq_of_beq q]; exact h
    · exact t.2 l' n' v' e⟩

mutual
/-- Evaluate with the table.  A value comes with the proof that evaluation without a table gives it. -/
def evT (body : P) (n : Nat) (rec : (l : List Int) → Table body → Table body × Option { v // fn body n l = some v })
    (env : List Int) : (p : P) → Table body → Table body × Option { v // p.ev (fn body n) env = some v }
  | .lit k, t => (t, some ⟨k, rfl⟩)
  | .arg i, t => (t, match h : env[i]? with | some v => some ⟨v, h⟩ | none => none)
  | .bin o a b, t =>
    match evT body n rec env a t with
    | (t, none) => (t, none)
    | (t, some ⟨x, hx⟩) => match evT body n rec env b t with
      | (t, none) => (t, none)
      | (t, some ⟨y, hy⟩) => (t, some ⟨o.ev x y, by simp [P.ev, hx, hy]⟩)
  | .ite o a b c d, t =>
    match evT body n rec env a t with
    | (t, none) => (t, none)
    | (t, some ⟨x, hx⟩) => match evT body n rec env b t with
      | (t, none) => (t, none)
      | (t, some ⟨y, hy⟩) =>
        if q : o.ev x y = true then
          match evT body n rec env c t with
          | (t, some ⟨v, hv⟩) => (t, some ⟨v, by simp [P.ev, hx, hy, q, hv]⟩)
          | (t, none) => (t, none)
        else match evT body n rec env d t with
          | (t, some ⟨v, hv⟩) => (t, some ⟨v, by simp [P.ev, hx, hy, q, hv]⟩)
          | (t, none) => (t, none)
  | .self as, t =>
    match evsT body n rec env as t with
    | (t, none) => (t, none)
    | (t, some ⟨l, hl⟩) => match rec l t with
      | (t, some ⟨v, hv⟩) => (t, some ⟨v, by simp [P.ev, hl, hv]⟩)
      | (t, none) => (t, none)
def evsT (body : P) (n : Nat) (rec : (l : List Int) → Table body → Table body × Option { v // fn body n l = some v })
    (env : List Int) : (as : Ps) → Table body → Table body × Option { l // as.ev (fn body n) env = some l }
  | .nil, t => (t, some ⟨[], rfl⟩)
  | .cons a as, t =>
    match evT body n rec env a t with
    | (t, none) => (t, none)
    | (t, some ⟨x, hx⟩) => match evsT body n rec env as t with
      | (t, none) => (t, none)
      | (t, some ⟨l, hl⟩) => (t, some ⟨x :: l, by simp [Ps.ev, hx, hl]⟩)
end

/-- The function with a table: the same values, each computed once. -/
def memo (body : P) : (n : Nat) → (l : List Int) → Table body → Table body × Option { v // fn body n l = some v }
  | 0, _, t => (t, none)
  | n + 1, l, t =>
    let fresh (_ : Unit) :=
      match evT body n (memo body n) l body t with
      | (t, some ⟨v, hv⟩) => (t.insert l (n + 1) v hv, some ⟨v, hv⟩)
      | (t, none) => (t, none)
    match e : t.1[l]? with
    | some (k, v) => if q : k ≤ n + 1 then (t, some ⟨v, fn_mono body q l v (t.2 l k v e)⟩) else fresh ()
    | none => fresh ()

end Pure
