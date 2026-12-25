/-! # Processes that run beside the program

One thread for each stream reads what the process writes and keeps it until Lisp asks for it, so
a process never waits for a slow reader, and Lisp never waits for a process unless it wants to.
Nothing here touches the heap. -/

namespace Proc

abbrev cfg : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .piped }

structure Stream where
  /-- What the stream has given and nobody took, the last byte first.  A list, because an array that
  two threads can see is copied by every push. -/
  buf : IO.Ref (List UInt8)
  /-- Whether it has ended.  Set after the last byte is in `buf`. -/
  ended : IO.Ref Bool

structure P where
  child : IO.Process.Child { cfg with stdin := .null }
  input : Option IO.FS.Handle
  out : Stream
  err : Stream
  code : Option UInt32 := none

initialize table : IO.Ref (Array (Option P)) ← IO.mkRef #[]

/-- Read until the end.  One byte at a time, because a longer read waits until it has them all;
the library under it reads what is there in one piece. -/
partial def pump (h : IO.FS.Stream) (s : Stream) : BaseIO Unit := do
  match ← (h.read 1).toBaseIO with
  | .ok b =>
    if b.isEmpty then s.ended.set true
    else
      let c := b.get! 0
      s.buf.modify (c :: ·)
      pump h s
  | .error _ => s.ended.set true

/-- `IO.Process.Child.pid`, which in Lean 4.36 takes over its argument and never releases it.  The
input of a process whose number was asked for could then not be closed. -/
@[extern "lean_io_process_child_pid"]
opaque pid {c : @& IO.Process.StdioConfig} : @& IO.Process.Child c → UInt32

/-- Read `h` in a thread of its own. -/
def watch (h : IO.FS.Stream) (s : Stream) : BaseIO Unit := do
  let _ ← (pump h s).asTask .dedicated

def start (cmd : String) (args : Array String) (cwd : String) (env : Array (String × Option String)) : IO (Nat × Nat) := do
  let child : IO.Process.Child cfg ← IO.Process.spawn { cfg with cmd, args, cwd := some cwd, env, setsid := true }
  let pid := pid child
  let (stdin, child) ← child.takeStdin
  let out : Stream := { buf := ← IO.mkRef [], ended := ← IO.mkRef false }
  let err : Stream := { buf := ← IO.mkRef [], ended := ← IO.mkRef false }
  watch (.ofHandle child.stdout) out
  watch (.ofHandle child.stderr) err
  let id ← table.modifyGet fun t => (t.size, t.push (some { child, input := some stdin, out, err }))
  return (id, pid.toNat)

/-! The terminal.  One thread reads what is typed, so waiting for a key can go together with waiting
for processes and timers. -/

/-- What was typed, last first.  256 stands for a pause: whether an ESC is a key by itself depends on
when the next one was pressed, not on when the program came to look. -/
structure Keys where
  buf : IO.Ref (List Nat)
  ended : IO.Ref Bool

initialize keys : IO.Ref (Option Keys) ← IO.mkRef none

/-- A read fails when the program was stopped by `C-z` and goes on; only when it fails again and again is
the terminal gone. -/
partial def pumpKeys (h : IO.FS.Stream) (k : Keys) (last : Nat) (failed : Nat := 0) : BaseIO Unit := do
  match ← (h.read 1).toBaseIO with
  | .ok b =>
    if b.isEmpty then again
    else
      let now ← IO.monoMsNow
      let c := (b.get! 0).toNat
      k.buf.modify fun l => if now > last + 20 then c :: 256 :: l else c :: l
      pumpKeys h k now
  | .error _ => again
where
  again : BaseIO Unit := do
    if failed ≥ 10 then k.ended.set true else
    IO.sleep 20
    match ← (IO.FS.Handle.mk "/dev/tty" .read).toBaseIO with
    | .ok h => pumpKeys (.ofHandle h) k last (failed + 1)
    | .error _ => k.ended.set true

def listen : IO Unit := do
  if (← keys.get).isNone then
    let k : Keys := { buf := ← IO.mkRef [], ended := ← IO.mkRef false }
    keys.set (some k)
    -- Not standard input: with a thread that waited on that, what was drawn after a slow start stayed
    -- invisible on macOS until a key was typed.  Why is not known.
    let h : IO.FS.Stream := .ofHandle (← IO.FS.Handle.mk "/dev/tty" .read)
    let _ ← (pumpKeys h k 0).asTask .dedicated

/-- The bytes typed so far with the pauses between them, or `none` when there will be no more. -/
def typed : IO (Option (List Nat)) := do
  match ← keys.get with
  | none => return none
  | some k =>
    let e ← k.ended.get
    let l ← k.buf.modifyGet fun l => (l.reverse, [])
    return if e && l.isEmpty then none else some l

/-- Run `stty` on the terminal of this program. -/
def stty (args : Array String) : IO String := do
  let c ← IO.Process.spawn { cmd := "/bin/stty", args, stdin := .inherit, stdout := .piped, stderr := .null }
  let o ← c.stdout.readToEnd
  let _ ← c.wait
  return o.trimAscii.toString

/-- One shell answers small questions about files: starting a program for each takes much longer. -/
initialize shell : IO.Ref (Option (IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null })) ← IO.mkRef none

partial def answer (h : IO.FS.Handle) (o : String) : IO String := do
  let l ← h.getLine
  if l.isEmpty then throw (IO.userError "The shell is gone") else
  if l.endsWith "\x01\n" then return o ++ (l.dropEnd 2).toString else answer h (o ++ l)

/-- What the shell command, one line, prints. -/
def ask (cmd : String) : IO String := do
  let c ← match ← shell.get with
    | some c => pure c
    | none =>
      let c ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", "cd /; while IFS= read -r c; do eval \"$c\"; printf '\\001\\n'; done"], stdin := .piped, stdout := .piped, stderr := .null }
      shell.set (some c); pure c
  c.stdin.putStr (cmd ++ "\n"); c.stdin.flush
  answer c.stdout ""

/-- How the terminal was before `raw`. -/
initialize before : IO.Ref (Option String) ← IO.mkRef none

def raw : IO Unit := do
  if (← before.get).isNone then
    before.set (some (← stty #["-g"]))
    let _ ← stty #["raw", "-echo", "-iexten"]

/-- Give the terminal back as it was: colors, screen, cursor and keys. -/
def cooked : IO Unit := do
  if let some s ← before.get then
    before.set none
    let out ← IO.getStdout
    out.putStr "\x1b[0m\x1b[?1006l\x1b[?1002l\x1b[?1000l\x1b[?2004l\x1b[0 q\x1b[?25h\x1b[?1049l"; out.flush
    let _ ← stty #[s]

def get (id : Nat) : IO (Option P) := return ((← table.get)[id]?).join
def set (id : Nat) (p : Option P) : IO Unit := table.modify (·.setIfInBounds id p)

/-- The number of bytes, the last first, that begin a character without finishing it. -/
def unfinished (b : List UInt8) : Nat :=
  let at_ (k : Nat) : Nat := (b.getD (k - 1) 0).toNat
  if at_ 1 ≥ 0xC0 then 1
  else if at_ 1 ≥ 0x80 ∧ at_ 2 ≥ 0xE0 then 2
  else if at_ 1 ≥ 0x80 ∧ at_ 2 ≥ 0x80 ∧ at_ 3 ≥ 0xF0 then 3
  else 0

/-- Take what is there, except a character of which only a part has come: the bytes, and whether
the stream has ended and nothing is left. -/
def take (s : Stream) : IO (ByteArray × Bool) := do
  let e ← s.ended.get
  -- A writer that has just begun gets a moment, so that long output does not come in crumbs.
  if !e && !(← s.buf.get).isEmpty then IO.sleep 1
  let l ← s.buf.modifyGet fun l => (l, [])
  let k := if e then 0 else unfinished l
  -- Only this thread takes, and what has come since stands before the bytes put back.
  if k > 0 then s.buf.modify (· ++ l.take k)
  return (⟨(l.drop k).toArray.reverse⟩, e && l.isEmpty)

/-- The exit code, once there is one. -/
def poll (id : Nat) : IO (Option UInt32) := do
  match ← get id with
  | none => return none
  | some p =>
    if p.code.isSome then return p.code
    let c ← p.child.tryWait
    if c.isSome then set id (some { p with code := c, input := none })
    return c

/-- Run a program to its end with the input `inp`: its status, output and errors. -/
def output (cmd : String) (args : Array String) (dir : String) (env : Array (String × Option String)) (inp : ByteArray) :
    IO (UInt32 × ByteArray × ByteArray) := do
  let child ← IO.Process.spawn { cmd, args, cwd := some dir, env, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let out ← IO.asTask child.stdout.readBinToEnd .dedicated
  let err ← IO.asTask child.stderr.readBinToEnd .dedicated
  -- A program need not read all of its input.
  let _ ← (feed stdin inp).toBaseIO
  let code ← child.wait
  return (code, ← IO.ofExcept out.get, ← IO.ofExcept err.get)
where
  feed (h : IO.FS.Handle) (b : ByteArray) : IO Unit := do if b.size > 0 then h.write b; h.flush

def send (id : Nat) (t : ByteArray) : IO Bool := do
  match (← get id).bind (·.input) with
  | none => return false
  | some h => match ← (do h.write t; h.flush : IO Unit).toBaseIO with
    | .ok _ => return true
    | .error _ => return false

def close (id : Nat) : IO Unit := do
  if let some p ← get id then set id (some { p with input := none })

end Proc
