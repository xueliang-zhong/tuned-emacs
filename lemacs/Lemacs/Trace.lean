import Lemacs.Machine
import Std.Data.HashMap
/-!
# Timelines for ui.perfetto.dev

The same Chrome JSON as `lisp/tuned-perf-trace.el` writes: one event to a line, `X` slices with
`ts` and `dur` in microseconds, `M` events that name the tracks, `C` counters, and `metadata`.

Tracing does not touch the machine.  The driver pauses it every `period` instructions, reads the
call stack out of the frames, and merges equal stacks into slices; slices of the collector and
primitives that do input or output are timed one by one.  Every event also has the number of
instructions executed, which does not depend on what else the computer is doing.
-/

open Heap
namespace Trace

structure Open where
  fn : Nat
  name : String
  start : Nat
  instr : Nat

structure State where
  file : String
  /-- Instructions between two looks at the stack. -/
  period : Nat := 20000
  t0 : Nat
  events : Array String := #[]
  stack : Array Open := #[]
  instr : Nat := 0
  names : Std.HashMap Nat String := {}
  looked : Nat := 0
  gcSlices : Nat := 0
  gcNs : Nat := 0
  gcMaxNs : Nat := 0
  gcMaxWork : Nat := 0
  samples : Nat := 0
  dropped : Nat := 0

initialize state : IO.Ref (Option State) ← IO.mkRef none

def limit : Nat := 1000000

def quote (s : String) : String := s.foldl (fun r c =>
  if c == '"' then r ++ "\\\"" else if c == '\\' then r ++ "\\\\" else if c == '\n' then r ++ "\\n"
  else if c.toNat < 32 then r ++ " " else r.push c) "\"" ++ "\""

/-- Nanoseconds as microseconds with three decimals. -/
def us (ns : Nat) : String :=
  let f := toString (ns % 1000)
  s!"{ns / 1000}.{String.ofList (List.replicate (3 - f.length) '0')}{f}"

def push (s : State) (e : String) : State :=
  if s.events.size ≥ limit then { s with dropped := s.dropped + 1 } else { s with events := s.events.push e }

def slice (s : State) (name cat : String) (tid start stop : Nat) (args : String) : State :=
  push s s!"\{\"name\":{quote name},\"ph\":\"X\",\"ts\":{us (start - s.t0)},\"pid\":1,\"cat\":\"{cat}\",\"dur\":{us (stop - start)},\"tid\":{tid},\"args\":\{{args}}}"

def counter (s : State) (name key : String) (at_ v : Nat) : State :=
  push s s!"\{\"name\":\"{name}\",\"ph\":\"C\",\"ts\":{us (at_ - s.t0)},\"pid\":1,\"args\":\{\"{key}\":{v}}}"

/-- The functions of all frames, outermost first. -/
def frames (m : M) : Array Nat := go 10000 m.bp #[] |>.reverse
where
  go : Nat → Nat → Array Nat → Array Nat
    | 0, _, o => o
    | n + 1, bp, o =>
      if bp ≤ 1 then o else
      let f := m.st.getD (bp - 1) .nil
      match m.h.get f with
      | .clos c _ =>
        let up := (m.st.getD (bp + c.np + 1) .nil).toNat
        let o := o.push f.idx
        if up < bp then go n up o else o
      | _ => o

/-- Names of functions are found through the symbols that hold them. -/
def nameAll (h : Heap) : Std.HashMap Nat String :=
  h.1.syms.foldl (init := {}) fun t v => match h.get v with
    | .sym n _ f _ _ => match h.get f with
      | .clos .. => if n.startsWith "%" && t.contains f.idx then t else t.insert f.idx n
      | .cons _ d => match h.get d with | .clos .. => t.insert d.idx (n ++ " (macro)") | _ => t
      | _ => t
    | _ => t

def close (s : State) (keep now : Nat) : State := Id.run do
  let mut s := s
  while s.stack.size > keep do
    let some o := s.stack.back? | break
    s := slice { s with stack := s.stack.pop } o.name "function" 6 o.start now s!"\"instructions\":{s.instr - o.instr}"
  return s

/-- Look at the stack: close what has returned, open what was called. -/
def sample (s : State) (m : M) (now : Nat) : State := Id.run do
  let fs := frames m
  let mut s := { s with samples := s.samples + 1 }
  let mut k := 0
  while k < fs.size && k < s.stack.size && (s.stack[k]?.map (·.fn)) == fs[k]? do k := k + 1
  s := close s k now
  if (fs.extract k fs.size).any (!s.names.contains ·) && (s.looked = 0 || s.samples ≥ s.looked + 50) then
    s := { s with names := nameAll m.h, looked := s.samples + 1 }
  for f in fs.extract k fs.size do
    s := { s with stack := s.stack.push { fn := f, name := s.names.getD f "lambda", start := now, instr := s.instr } }
  if s.samples % 8 = 1 then s := counter s "heap objects" "live" now m.h.1.used
  return s

def phase (h : Heap) : String := if h.1.marking then "mark" else if h.resting then "rest" else "sweep"

/-- A collector slice that took the heap from `h` with `debt` to `h'`. -/
def gc (s : State) (before after : String) (debt work cyc start stop used : Nat) : State :=
  let s := { s with gcSlices := s.gcSlices + 1, gcNs := s.gcNs + (stop - start), gcMaxNs := max s.gcMaxNs (stop - start), gcMaxWork := max s.gcMaxWork work }
  if before == "rest" && after == "rest" then s else
  slice s s!"gc {if before == "rest" then after else before}" "gc" 4 start stop
    s!"\"charged\":{debt},\"work\":{work},\"cycle\":{cyc},\"live\":{used},\"phase\":\"{after}\",\"instructions\":{s.instr}"

def io (s : State) (name : String) (start stop : Nat) : State :=
  slice s name "io" 10 start stop s!"\"instructions\":{s.instr}"

def track (tid : Nat) (name : String) : String :=
  s!"\{\"name\":\"thread_name\",\"ph\":\"M\",\"ts\":0,\"pid\":1,\"tid\":{tid},\"args\":\{\"name\":\"{name}\"}}"

def json (s : State) (now : Nat) : String :=
  let s := close s 0 now
  let head := #["{\"name\":\"process_name\",\"ph\":\"M\",\"ts\":0,\"pid\":1,\"args\":{\"name\":\"lemacs\"}}",
    track 6 "functions", track 4 "gc", track 10 "files and processes"]
  let lines := (head ++ s.events).map ("    " ++ ·)
  let meta_ := [("runtime", quote "lemacs"), ("instructions", toString s.instr), ("sample-period-instructions", toString s.period),
    ("samples", toString s.samples), ("gc-slices", toString s.gcSlices), ("gc-us", us s.gcNs), ("gc-longest-slice-us", us s.gcMaxNs),
    ("gc-largest-slice-work", toString s.gcMaxWork), ("dropped-events", toString s.dropped), ("duration-us", us (now - s.t0))]
  "{\n  \"displayTimeUnit\": \"ms\",\n  \"traceEvents\": [\n" ++ String.intercalate ",\n" lines.toList ++
    "\n  ],\n  \"metadata\": {\n" ++ String.intercalate ",\n" (meta_.map fun (k, v) => s!"    \"{k}\": {v}") ++ "\n  }\n}\n"

def start (file : String) (period : Nat) : IO Unit := do
  state.set (some { file, period := max 100 period, t0 := ← IO.monoNanosNow })

/-- Write the file; the name of it, or `none` when nothing was recorded. -/
def stop : IO (Option String) := do
  match ← state.get with
  | none => return none
  | some s =>
    state.set none
    IO.FS.writeFile s.file (json s (← IO.monoNanosNow))
    return some s.file

end Trace
