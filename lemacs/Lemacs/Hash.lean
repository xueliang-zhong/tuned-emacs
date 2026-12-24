import Lemacs.Ops
/-! # Equality, hashing and hash tables -/

open Heap

namespace Equal

/-- `equal`: the same structure.  Lists are followed without using stack. -/
def eqv (h : Heap) : (fuel : Nat) → Val → Val → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    if a == b then true else if a.isInt || b.isInt then false else
    match h.get a, h.get b with
    | .cons x r, .cons y s => eqv h fuel x y && eqv h fuel r s
    | .str s _, .str t _ => s.size == t.size && s == t
    | .flo x, .flo y => x.toBits == y.toBits
    | .vec s, .vec t => all fuel s t
    | .record s, .record t => all fuel s t
    -- Functions that keep their source: the same source, and equal captured values.
    | .clos c s, .clos d t =>
      let x := c.ks.getD 0 .nil
      let y := d.ks.getD 0 .nil
      h.isVec x && h.isVec y && eqv h fuel x y && all fuel s t
    | .marker b s, .marker c t => b == c && (match h.get b with | .buf b _ => b.marks.getD s 0 / 2 == b.marks.getD t 0 / 2 | _ => true)
    | _, _ => false
where
  all (fuel : Nat) (s t : Array Val) : Bool :=
    s.size == t.size && (List.range s.size).all fun i => eqv h fuel (s.getD i .nil) (t.getD i .nil)

def fuel : Nat := 10000000

def eql (h : Heap) (a b : Val) : Bool :=
  a == b || (match h.get a, h.get b with | .flo x, .flo y => x.toBits == y.toBits | _, _ => false)

def test (h : Heap) (t : Nat) (a b : Val) : Bool :=
  if t = 0 then a == b else if t = 1 then eql h a b else eqv h fuel a b

@[inline] def mix (a b : UInt64) : UInt64 := let x := a ^^^ b; (x * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (x >>> 29)

def hashV (h : Heap) : (depth : Nat) → Val → UInt64
  | 0, _ => 7
  | n + 1, v =>
    if v.isInt then mix 1 v.bits.toUInt64 else
    match h.get v with
    | .cons a d => mix (hashV h n a) (hashV h n d)
    | .str s _ => s.foldl (fun r c => mix r c.toUInt64) 3
    | .flo x => mix 5 x.toBits
    | .vec a => a.foldl (init := (11, 0)) (fun (r, k) x => if k < 8 then (mix r (hashV h n x), k + 1) else (r, k + 1)) |>.1
    | .record a => a.foldl (init := (13, 0)) (fun (r, k) x => if k < 8 then (mix r (hashV h n x), k + 1) else (r, k + 1)) |>.1
    | .clos c _ => let x := c.ks.getD 0 .nil; if h.isVec x then mix 17 (hashV h n x) else mix 1 v.bits.toUInt64
    | _ => mix 1 v.bits.toUInt64

def hash (h : Heap) (t : Nat) (v : Val) : Nat :=
  let r := if t = 0 then mix 1 v.bits.toUInt64
    else if t = 1 then (match h.get v with | .flo x => mix 5 x.toBits | _ => mix 1 v.bits.toUInt64)
    else hashV h 7 v
  (r >>> 8).toNat

end Equal

namespace Tbl

/-- Find the entry of `k`, and prove that it is one: a found index holds a key equal to `k`. -/
def find (h : Heap) (t : Tbl) (k : Val) (hash : Nat) :
    Option { n : Nat // ∃ hn : n < t.keys.size, t.keys[n] ≠ .unbound ∧ Equal.test h t.test t.keys[n] k = true } :=
  if t.idx.size = 0 then none else probe t.idx.size (hash % t.idx.size)
where
  probe : (fuel i : Nat) → Option { n : Nat // ∃ hn : n < t.keys.size, t.keys[n] ≠ .unbound ∧ Equal.test h t.test t.keys[n] k = true }
    | 0, _ => none
    | fuel + 1, i =>
      match t.idx.getD i 0 with
      | 0 => none
      | n + 1 =>
        let next := if i + 1 = t.idx.size then 0 else i + 1
        if t.hs.getD n 0 = hash then
          if hn : n < t.keys.size then
            if e : t.keys[n] ≠ .unbound ∧ Equal.test h t.test t.keys[n] k = true then some ⟨n, hn, e⟩
            else probe fuel next
          else none
        else probe fuel next

def place (idx : Array Nat) (n hash : Nat) : (fuel i : Nat) → Array Nat
  | 0, _ => idx
  | fuel + 1, i => if idx.getD i 0 = 0 then idx.setIfInBounds i (n + 1)
      else place idx n hash fuel (if i + 1 = idx.size then 0 else i + 1)

/-- The hash of an entry without a key. -/
def gone : Nat := 2 ^ 61

def reindex (hs : Array Nat) (size : Nat) : Array Nat :=
  (hs.foldl (fun (idx, n) x => (if x = gone then idx else place idx n x size (x % size), n + 1))
    (Array.replicate size 0, 0)).1

/-- Add an entry whose key is not in the table. -/
def add (t : Tbl) (k v : Val) (hash : Nat) : Tbl :=
  match t with
  | { test, keys, vals, hs, idx, live, free, fill, weak } =>
    let reuse := free.size ≠ 0
    let n := if reuse then free.getD (free.size - 1) 0 else keys.size
    let keys := if reuse then keys.setIfInBounds n k else keys.push k
    let vals := if reuse then vals.setIfInBounds n v else vals.push v
    let hs := if reuse then hs.setIfInBounds n hash else hs.push hash
    let count := hs.size
    if 3 * (fill + 1) > 2 * idx.size then
      let idx := reindex hs (max 8 (4 * count))
      { test, keys, vals, hs, idx, live := live + 1, free := free.pop, fill := count, weak }
    else
      let size := idx.size
      { test, keys, vals, hs, idx := place idx n hash size (hash % size), live := live + 1, free := free.pop, fill := fill + 1, weak }

def addF (k v : Val) (hash : Nat) : Obj → Obj | .hash t => .hash (t.add k v hash) | o => o
def setF (n : Nat) (v : Val) : Obj → Obj
  | .hash { test, keys, vals, hs, idx, live, free, fill, weak } =>
    .hash { test, keys, vals := vals.setIfInBounds n v, hs, idx, live, free, fill, weak }
  | o => o
def removeF (n : Nat) : Obj → Obj
  | .hash { test, keys, vals, hs, idx, live, free, fill, weak } =>
    .hash { test, keys := keys.setIfInBounds n .unbound, vals := vals.setIfInBounds n .nil, hs := hs.setIfInBounds n gone
            idx, live := live - 1, free := free.push n, fill, weak }
  | o => o
def clearF : Obj → Obj | .hash t => .hash { test := t.test, weak := t.weak } | o => o

theorem addF_ok (k v hash) : HD.Changes (addF k v hash) k v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by
    cases o <;> simp only [addF, Obj.child]
    case hash t =>
      have pushed : ∀ (a : Array Val) (r : Prop) [Decidable r] n x, c ∈ (if r then a.setIfInBounds n x else a.push x) →
          c ∈ a ∨ c = x := by
        intro a r _ n x hc
        split at hc
        · exact Array.mem_or_eq_of_mem_setIfInBounds hc
        · exact Array.mem_push.1 hc
      have key : ∀ w, c ∈ (t.add k v hash).keys ∨ c ∈ (t.add k v hash).vals ∨ c = w →
          (t.add k v hash).weak = w → w = t.weak → (c ∈ t.keys ∨ c ∈ t.vals ∨ c = t.weak) ∨ c = k ∨ c = v := by
        intro w hc _ hw
        rcases hc with hc | hc | hc
        · have : c ∈ t.keys ∨ c = k := by
            unfold add at hc; simp only at hc; split at hc <;> exact pushed _ _ _ _ hc
          exact this.elim (.inl ∘ .inl) (.inr ∘ .inl)
        · have : c ∈ t.vals ∨ c = v := by
            unfold add at hc; simp only at hc; split at hc <;> exact pushed _ _ _ _ hc
          exact this.elim (.inl ∘ .inr ∘ .inl) (.inr ∘ .inr)
        · exact .inl (.inr (.inr (hc.trans hw)))
      exact fun hc => key _ hc rfl (by unfold add; simp only; split <;> rfl)
    all_goals exact .inl⟩
theorem setF_ok (n v) : HD.Changes (setF n v) v v :=
  ⟨fun o => by cases o <;> rfl, fun o c => by
    cases o <;> simp only [setF, Obj.child]
    case hash t =>
      rintro (h | h | h)
      · exact .inl (.inl h)
      · exact (Array.mem_or_eq_of_mem_setIfInBounds h).elim (.inl ∘ .inr ∘ .inl) (.inr ∘ .inl)
      · exact .inl (.inr (.inr h))
    all_goals exact .inl⟩
theorem removeF_ok (n) : HD.Changes (removeF n) .unbound .nil :=
  ⟨fun o => by cases o <;> rfl, fun o c => by
    cases o <;> simp only [removeF, Obj.child]
    case hash t =>
      rintro (h | h | h)
      · exact (Array.mem_or_eq_of_mem_setIfInBounds h).elim (.inl ∘ .inl) (.inr ∘ .inl)
      · exact (Array.mem_or_eq_of_mem_setIfInBounds h).elim (.inl ∘ .inr ∘ .inl) (.inr ∘ .inr)
      · exact .inl (.inr (.inr h))
    all_goals exact .inl⟩
theorem clearF_ok : HD.Changes clearF .nil .nil :=
  ⟨fun o => by cases o <;> rfl, fun o c => by cases o <;> simp only [clearF, Obj.child] <;> simp <;> grind⟩

/-- Entries in insertion order. -/
def entries (t : Tbl) : Array (Val × Val) := (t.keys.zip t.vals).filter fun (k, _) => k != .unbound

end Tbl
