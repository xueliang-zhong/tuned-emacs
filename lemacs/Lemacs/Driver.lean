import Lemacs.Table
import Lemacs.PrimSys
/-! # Starting the machine, and serving its requests -/

open Heap

def basePrims : Array Prim := PD.prims ++ PT.prims ++ PS.prims

/-- Every primitive, and one that knows how many arguments they take. -/
def allPrims : Array Prim := basePrims.push <| PD.p "%subr-arity" 1 (some 1) fun h as =>
  match h.get (as.getD 0 .nil) with
  | .subr i => .ok <| match basePrims[i]? with
    | some q => .cons (.int q.min) (match q.max with | some n => .int n | none => .sym "many")
    | none => .cons (.int 1) (.int 1)
  | _ => .ok (.v .nil)

namespace Driver

/-- Continue a machine that waits for a primitive that does input or output. -/
def serve (m : M) (id n : Nat) : IO M :=
  match m with
  | ⟨h, st, is, ks, caps, pc, bp, hp, np, _, prims, inv⟩ => do
    match prims[id]? with
    | some ⟨_, _, _, .io f, _⟩ =>
      let as := st.extract (st.size - n) st.size
      have sa := inv.a.extract (st.size - n) st.size
      match ← f h as sa with
      | .ok h' v le s =>
        let i := inv.mono le
        return ⟨h', (st.shrink (st.size - (n + 1))).push v, is, ks, caps, pc, bp, hp, np, .run, prims,
          ⟨(M.shrink_safe i.a _).push s, i.b, i.c⟩⟩
      | .err h' t d le s => return (⟨h', st, is, ks, caps, pc, bp, hp, np, .run, prims, inv.mono le⟩ : M).signal t d s.1 s.2
    | _ => return ⟨h, st, is, ks, caps, pc, bp, hp, np, .fail, prims, inv⟩

/-- Alternate between the machine, which is proved, and the outside. -/
partial def run (m : M) (cache : Pure.Cache := #[]) (stop : Bool := true) : IO M := do
  match ← Trace.state.get with
  | none =>
    let (cache, stop, _, ⟨m, _⟩) := Pure.advance false (2 ^ 60) (2 ^ 60) stop cache m
    match m.status with
    | .io id n => run (← serve m id n) cache stop
    | _ => return m
  | some t =>
    Trace.state.set none
    let (cache, stop, left, ⟨m, _⟩) := Pure.advance true (2 ^ 60) t.period stop cache m
    let now ← IO.monoNanosNow
    let t := Trace.sample { t with instr := t.instr + (t.period - left) } m now
    match m.status with
    | .io id n =>
      Trace.state.set (some t)
      let m ← serve m id n
      let after ← IO.monoNanosNow
      Trace.state.modify (·.map fun t => Trace.io t (((allPrims[id]?).map (·.name)).getD "io") now after)
      run m cache stop
    | .run =>
      if m.h.1.debt < m.h.1.slice then Trace.state.set (some t); run m cache stop else
      -- The collector is due: one slice, timed by itself, and the instruction after it.
      let before := Trace.phase m.h; let debt := m.h.1.debt; let work := debt * max 2 m.h.1.effort
      let start ← IO.monoNanosNow
      let m := m.gc.step
      let used := m.h.1.used
      let after ← IO.monoNanosNow
      Trace.state.set (some (Trace.gc t before (Trace.phase m.h) debt work m.h.1.cycles start after used))
      run m cache stop
    | _ => Trace.state.set (some t); return m

def haltCode : Code := { is := #[.halt], ks := #[], req := 0, opt := 0, rest := false }
def resumeCode : Code := { is := #[.resume], ks := #[], req := 2, opt := 0, rest := false }

/-- Values of the symbols and the function cells of the primitives. -/
def setup : Heap :=
  let h := S.names.foldl (fun h n => (h.intern n).1.1) Heap.initial
  let (h, _) := allPrims.foldl (fun (h, i) p =>
    let ⟨(h1, s), _, ss⟩ := h.intern p.name
    let ⟨(h2, f), e, sf, _⟩ := h1.mk (.subr i) (fun _ => False.elim) rfl
    have _ := ss; have _ := e
    (h2.write s (setFunc f) f f (setFunc_ok f) sf sf, i + 1)) (h, 0)
  let ⟨(h, r), _, sr, _⟩ := h.mk (.clos resumeCode #[]) (by rintro c (h | h) <;> simp [resumeCode] at h) rfl
  h.write S.resume (setValue r) r r (setValue_ok r) sr sr

/-- A machine at rest, with a frame that stops when a call returns to it. -/
def fresh (h : Heap) : M :=
  let ⟨(h, f), _, sf, _⟩ := h.mk (.clos haltCode #[]) (by rintro c (h | h) <;> simp [haltCode] at h) rfl
  let m : M := { h, st := #[f, .ofNat 0, .ofNat 0], is := #[], ks := #[], caps := #[], pc := 0, bp := 1, hp := 0, np := 0
                 status := .run, prims := allPrims
                 inv := ⟨by intro v hv; simp at hv; rcases hv with rfl | rfl
                            · exact sf
                            all_goals exact h.safe_ofNat _, AllSafe.empty _, AllSafe.empty _⟩ }
  m.load 1

/-- Call the value `f` with one argument described by a tree.  The result is on top of the stack. -/
def call (m : M) (f : String) (arg : Tree) : IO M := do
  let m := m.run1 0 fun h _ _ => .ofAfter (h.intern f)
  let m := m.run1 0 fun h _ _ => .ofAfter (h.build arg)
  run ({ m with status := .run }.exec (.call 1))

def message (m : M) : String := Read.toStr (Print.prin1 m.h (m.peek 0))

/-- Compile and run the forms of the core library, which use no macros. -/
partial def forms (m : M) (t : Array Nat) (i : Nat) : IO M := do
  let ⟨j, _⟩ := Read.skip t i
  if j ≥ t.size then return m else
  match Read.form t j 1000 with
  | .error e => throw (.userError s!"core.el: {e.tag} at {j}")
  | .ok ⟨(f, k), _⟩ =>
    let m := m.run1 0 fun h _ _ => match h.build f with
      | ⟨(h1, v), l, _⟩ => (Compile.compile h1 v true).after l
    let m ← if m.status == .run then run (m.exec (.call 0)) else pure m
    if m.status != .done then throw (.userError s!"core.el: {message m} in {Read.toStr (t.extract j (min k (j + 60)))}")
    forms { m.pop with status := .run, pc := 0 } t k

end Driver
