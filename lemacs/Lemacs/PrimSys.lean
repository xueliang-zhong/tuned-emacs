import Lemacs.Md5
import Lemacs.PrimText
import Lemacs.Compile
import Lemacs.ByteCode
import Lemacs.Trace
import Lemacs.Process
import Preloaded
import Std.Data.HashMap
import Std.Time.DateTime.Timestamp
/-! # Primitives that reach the outside: files, processes, time, streams

Each one runs while the machine is stopped, and hands back a heap with the usual proofs. -/

open Heap
namespace PS
open PD (a str int nat p bool nil)
open PT (with_)

def fileErr (what path : String) (e : IO.Error) : Err :=
  let why := match e with
    | .noFileOrDirectory .. => "No such file or directory" | .permissionDenied .. => "Permission denied"
    | .alreadyExists .. => "File exists" | .inappropriateType .. => "Is a directory" | e => toString e
  ⟨match e with
    | .noFileOrDirectory .. => "file-missing" | .alreadyExists .. => "file-already-exists"
    | .permissionDenied .. => "permission-denied" | _ => "file-error", [.str what, .str why, .str path]⟩

def seconds (t : IO.FS.SystemTime) : Int := t.1

/-- A primitive that does something and describes its result. -/
def io (f : Heap → Array Val → ExceptT Err IO Tree) : Impl := .io fun h as _ => do
  return Res.out (← (f h as).run)

def act (what path : String) (x : IO α) : ExceptT Err IO α := do
  match ← (x.toBaseIO : BaseIO _) with | .ok r => return r | .error e => throw (fileErr what path e)

def s (h : Heap) (v : Val) : ExceptT Err IO String := do
  match str h v with | .ok t => return Read.toStr t | .error e => throw e
def lift (x : Except Err α) : ExceptT Err IO α := match x with | .ok r => pure r | .error e => throw e

def i (name : String) (min : Nat) (max : Option Nat) (f : Heap → Array Val → ExceptT Err IO Tree) : Prim :=
  ⟨name, min, max, io f, false⟩

def decode := Chars.decode

/-- The bytes to write for a string. -/
def raw (h : Heap) (v : Val) : ExceptT Err IO ByteArray := do
  match str h v with | .ok t => return Chars.encode t (PD.isBytes h v) | .error e => throw e

def strings (h : Heap) (v : Val) : ExceptT Err IO (Array String) := do
  (h.walk v).elems.mapM (s h)

def environment (h : Heap) (v : Val) : ExceptT Err IO (Array (String × Option String)) :=
  (h.walk v).elems.mapM fun v => match h.get v with
    | .cons k x => do pure (← s h k, ← if x.isNil then pure none else do pure (some (← s h x)))
    | _ => throw (.wrongType "consp" v)

/-- Later heaps, in which nothing safe was lost. -/
abbrev Later (h : Heap) := { h' : Heap // Heap.Le h h' }

/-- Give a name without a function the definition `d`. -/
def markFunc (h : Heap) (d : Val) (sd : h.Safe d) (name : String) : Later h :=
  let ⟨(h1, s), l, _⟩ := h.intern name
  if (match h1.get s with | .sym _ _ f .. => f.isNil | _ => false) then
    ⟨h1.write s (Heap.setFunc d) d d (Heap.setFunc_ok d) (l _ sd) (l _ sd),
      l.trans (Heap.write_le h1 s (Heap.setFunc d) d d (Heap.setFunc_ok d) (l _ sd) (l _ sd))⟩
  else ⟨h1, l⟩

/-- Say of a name without a value that it has one, to be computed when it is wanted. -/
def markVar (h : Heap) (name : String) : Later h :=
  let ⟨(h1, s), l, _⟩ := h.intern name
  if (match h1.get s with | .sym _ v .. => v == .unbound | _ => false : Bool) then
    ⟨h1.poke s (PD.flagF 9) (PD.flagF_ok 9), l.trans (Heap.poke_le h1 s (PD.flagF 9) (PD.flagF_ok 9))⟩
  else ⟨h1, l⟩

/-- The bytes from `i` to `j` as a string. -/
def piece (b : ByteArray) (i j : Nat) : String := String.fromUTF8! (b.extract i j)

def endOf (b : ByteArray) (c : UInt8) : (fuel i : Nat) → Nat
  | 0, i => i
  | f + 1, i => if i ≥ b.size ∨ b.get! i = c ∨ b.get! i = 10 then i else endOf b c f (i + 1)

/-- The names of a line up to a bar; the ones after it are private, and looked up when they are missing. -/
def words (b : ByteArray) (stop : Nat) : (fuel i : Nat) → List String → List String
  | 0, _, r => r
  | f + 1, i, r =>
    if i ≥ stop then r else
    let j := endOf b 32 b.size i
    if j = i then words b stop f (i + 1) r else
    if b.get! i = 124 ∧ j = i + 1 then r else words b stop f (j + 1) (piece b i j :: r)

def markFuncs (d : Val) : List String → (h : Heap) → h.Safe d → Later h
  | [], h, _ => ⟨h, fun _ s => s⟩
  | n :: ns, h, sd =>
    let ⟨h1, l1⟩ := markFunc h d sd n
    let ⟨h2, l2⟩ := markFuncs d ns h1 (l1 _ sd)
    ⟨h2, l1.trans l2⟩

/-- Where the table says something of a name: the file that has it as a function (F) or a variable (V), and
the places after `NAME ` in lines for values (=), autoloads (:), variables in files (~) and indentation (>), and options (*). -/
def places (b : ByteArray) : Std.HashMap String (Nat × Nat) := go 3000 0 {}
where
  line (i : Nat) : Nat := endOf b 10 b.size i
  add (kind : String) (file : Nat) (stop : Nat) : (fuel i : Nat) → Std.HashMap String (Nat × Nat) → Std.HashMap String (Nat × Nat)
    | 0, _, m => m
    | f + 1, i, m =>
      if i ≥ stop then m else
      let j := endOf b 32 b.size i
      if j = i ∨ (b.get! i = 124 ∧ j = i + 1) then add kind file stop f (j + 1) m
      else add kind file stop f (j + 1) (m.insertIfNew (kind ++ piece b i j) (file, j))
  rest (kind : String) : (fuel i : Nat) → Std.HashMap String (Nat × Nat) → Std.HashMap String (Nat × Nat)
    | 0, _, m => m
    | f + 1, i, m =>
      if i ≥ b.size then m else
      let e := line i
      let c := b.get! i
      let special := c = 58 ∨ c = 126 ∨ c = 33 ∨ c = 62 ∨ c = 42
      let from_ := if special then i + 1 else i
      let j := endOf b 32 b.size from_
      let k := if c = 58 then ":" else if c = 126 then "~" else if c = 33 then "!" else if c = 62 then ">" else if c = 42 then "*" else kind
      rest kind f (e + 1) (if j < e then m.insertIfNew (k ++ piece b from_ j) (j + 1, e) else m)
  go : (fuel i : Nat) → Std.HashMap String (Nat × Nat) → Std.HashMap String (Nat × Nat)
    | 0, _, m => m
    | f + 1, i, m =>
      if i ≥ b.size then m else
      if b.get! i = 61 then rest "=" b.size (line i + 1) m else
      let e0 := line i; let e1 := line (e0 + 1); let e2 := line (e1 + 1); let e3 := line (e2 + 1)
      go f (e3 + 1) (add "V" i e3 e3 (e2 + 3) (add "F" i e2 e2 (e1 + 3) (add "F" i e1 e1 (e0 + 3) m)))

/-- Made when it is first wanted, and once. -/
def index : Thunk (ByteArray × Std.HashMap String (Nat × Nat)) := Thunk.mk fun _ => let b := preloaded.toUTF8; (b, places b)

/-- Four lines for each file: its name, functions, macros and variables; values follow after `=`. -/
def markAll (b : ByteArray) : (fuel i : Nat) → (h : Heap) → Later h
  | 0, _, h => ⟨h, fun _ s => s⟩
  | fuel + 1, i, h =>
    if i ≥ b.size ∨ b.get! i = 61 then ⟨h, fun _ s => s⟩ else
    let line (i : Nat) := endOf b 10 b.size i
    let e0 := line i; let e1 := line (e0 + 1); let e2 := line (e1 + 1); let e3 := line (e2 + 1)
    -- After a + only the macros count now: a function that a bare Emacs lacks is not there until it is called.
    let more := b.get! i = 43
    let i := if more then i + 1 else i
    let names (e e' : Nat) (all : Bool := false) := if more && !all then [] else words b e' (e' - e) (e + 2) []
    let lazy (m : Bool) : Tree := .list [.sym "%lazy", .str (piece b i e0), if m then .v .t else .v .nil]
    let ⟨(h1, d), l1, s1⟩ := h.build (lazy false)
    let ⟨h2, l2⟩ := markFuncs d (names e0 e1) h1 s1
    let ⟨(h3, d), l3, s3⟩ := h2.build (lazy true)
    let ⟨h4, l4⟩ := markFuncs d (names e1 e2 true) h3 s3
    let ⟨h5, l5⟩ := (names e2 e3).foldl (init := (⟨h4, fun _ s => s⟩ : Later h4)) fun ⟨h, l⟩ n =>
      let ⟨h', l'⟩ := markVar h n; ⟨h', l.trans l'⟩
    let ⟨h6, l6⟩ := markAll b fuel (e3 + 1) h5
    ⟨h6, l1.trans (l2.trans (l3.trans (l4.trans (l5.trans l6))))⟩

def prims : Array Prim := #[
  p "%preloaded" 0 (some 0) fun _ _ => .ok (.str preloaded),
  -- The file that has the function or, with a second argument, the variable of this name; or nil.
  p "%preloaded-file" 2 (some 2) fun h as => do
    let n ← PD.symName h (a as 0)
    let (b, m) := index.get
    return match m[(if (a as 1).isNil then "F" else "V") ++ n]? with
      | some (i, _) => .str (piece b (if b.get! i = 43 then i + 1 else i) (endOf b 10 b.size i))
      | none => nil,
  -- The rest of the line for a name: the first argument says which kind, one of = : ~
  p "%preloaded-line" 2 (some 2) fun h as => do
    let k ← str h (a as 0); let n ← PD.symName h (a as 1)
    let (b, m) := index.get
    return match m[Read.toStr k ++ n]? with | some (i, e) => .str (piece b i e) | none => nil,
  ⟨"%mark-preloaded", 0, some 0, .fn fun h _ _ =>
    let ⟨h1, l⟩ := markAll preloaded.toUTF8 1000 0 h
    (Out.val (h := h1) .nil h1.safe_nil).after l, false⟩,
  ⟨"%byte-code", 3, none, .fn fun h as _ => BC.function h as, false⟩,
  ⟨"make-closure", 1, none, .fn fun h as _ => BC.closure h (as.getD 0 .nil) (as.extract 1 as.size), false⟩,
  ⟨"%compile", 2, some 2, .f2 fun h f l _ _ => Compile.compile h f !l.isNil, false⟩,
  p "%gc-stats" 0 (some 0) fun h _ => .ok (.list [.int h.1.used, .int h.1.objs.size, .int h.1.cycles,
    .sym (if h.1.marking then "mark" else if h.resting then "rest" else "sweep"),
    .int h.1.slice, .int h.1.effort, .int h.1.threshold, .int h.1.fresh]),
  ⟨"%gc-tune", 3, some 3, .f3 fun h x y z _ _ _ =>
    let k (v : Val) (d : Nat) := if v.isInt && v.toNat > 0 then v.toNat else d
    .ok (h.tune h.1.mdata (k x h.1.slice) (max 2 (k y h.1.effort)) (k z h.1.threshold)) .nil
      (h.tune_ext ..).le (safe_nil _), false⟩,
  i "%write" 2 (some 2) fun h as => do
    let t ← raw h (a as 0)
    if (a as 1).toNat = 2 then do (← IO.getStdout).flush; (← IO.getStderr).write t else (← IO.getStdout).write t
    return nil,
  i "%trace-start" 2 (some 2) fun h as => do Trace.start (← s h (a as 0)) (← lift (nat h (a as 1))); return .v (a as 0),
  i "%trace-stop" 0 (some 0) fun _ _ => do
    return match ← act "Writing the trace" "" Trace.stop with | some f => .str f | none => nil,
  i "%flush" 0 (some 0) fun _ _ => do (← IO.getStdout).flush; return nil,
  i "%read-line" 0 (some 0) fun _ _ => do
    (← IO.getStdout).flush
    let l ← (← IO.getStdin).getLine; return if l.isEmpty then nil else .str l,
  i "%tty-raw" 0 (some 0) fun _ _ => do let _ ← act "Setting up the terminal" "" (do Proc.raw; Proc.listen); return .v .t,
  i "%tty-cooked" 0 (some 0) fun _ _ => do let _ ← act "Giving back the terminal" "" Proc.cooked; return nil,
  i "%tty-size" 0 (some 0) fun _ _ => do return .str (← act "Asking for the size" "" (Proc.stty #["size"])),
  -- The bytes typed since the last call, or t when the terminal is gone.
  i "%tty-typed" 0 (some 0) fun _ _ => do return match ← act "Reading keys" "" Proc.typed with | some l => .list (l.map fun b => .int (b : Nat)) | none => .v .t,
  p "%text-kind" 1 (some 1) fun h as => do
    let k := Chars.kind (← str h (a as 0))
    return .list [bool k.raw, bool k.c1, bool k.multi, bool k.null, .int k.crlf, .int k.lf, .int k.cr],
  p "%recode" 2 (some 2) fun h as => do return .chars (Chars.recode (← str h (a as 0)) (a as 1).toNat),
  i "%tty-p" 0 (some 0) fun _ _ => do return bool (← (← IO.getStdin).isTty),
  -- The file, whether to keep single bytes, and which bytes: from, to.
  i "%slurp" 1 (some 4) fun h as => do
    let decode := if (a as 1).isNil then decode else Chars.decodeMixed
    let f ← s h (a as 0)
    if f == "/dev/stdin" then return .chars (decode (← (← IO.getStdin).readBinToEnd)) else
    let b ← act "Opening input file" f (IO.FS.readBinFile f)
    if (a as 2).isNil && (a as 3).isNil then return .chars (decode b) else
    let to := if (a as 3).isNil then b.size else min b.size (a as 3).toNat
    return .chars (decode (b.extract (if (a as 2).isNil then 0 else (a as 2).toNat) to)),
  i "%spit" 3 (some 3) fun h as => do
    let f ← s h (a as 0); let t ← raw h (a as 1)
    act "Opening output file" f do
      let hd ← IO.FS.Handle.mk f (if (a as 2).isNil then .write else .append); hd.write t
    return nil,
  i "%file-type" 1 (some 1) fun h as => do
    match ← ((System.FilePath.metadata (← s h (a as 0))).toBaseIO : BaseIO _) with
    | .ok m => return .list [.sym (match m.type with | .dir => "dir" | .symlink => "link" | _ => "file"), .int m.byteSize.toNat, .int (PS.seconds m.modified), .int m.modified.2.toNat]
    | .error _ => return nil,
  -- `%file-type` tells of what a link leads to; this one of the link itself.
  i "%link-p" 1 (some 1) fun h as => do
    match ← ((System.FilePath.symlinkMetadata (← s h (a as 0))).toBaseIO : BaseIO _) with
    | .ok m => return bool (match m.type with | .symlink => true | _ => false)
    | .error _ => return nil,
  -- Whether a file that is there can be opened for reading, or with a second argument for writing; it stays as it is.
  i "%can-open" 2 (some 2) fun h as => do
    match ← ((IO.FS.Handle.mk (← s h (a as 0)) (if (a as 1).isNil then .read else .append)).toBaseIO : BaseIO _) with
    | .ok _ => return .v .t
    | .error _ => return nil,
  i "%readdir" 1 (some 1) fun h as => do
    let f ← s h (a as 0)
    return .list ((← act "Opening directory" f (System.FilePath.readDir f)).toList.map fun e => .str e.fileName),
  i "%unlink" 1 (some 1) fun h as => do let f ← s h (a as 0); act "Removing old name" f (IO.FS.removeFile f); return nil,
  i "%rmdir" 1 (some 1) fun h as => do let f ← s h (a as 0); act "Removing directory" f (IO.FS.removeDir f); return nil,
  i "%mkdir" 1 (some 1) fun h as => do let f ← s h (a as 0); act "Creating directory" f (IO.FS.createDir f); return nil,
  i "%rename" 2 (some 2) fun h as => do
    let f ← s h (a as 0); act "Renaming" f (IO.FS.rename f (← s h (a as 1))); return nil,
  i "%realpath" 1 (some 1) fun h as => do let f ← s h (a as 0); return .str (← act "Resolving" f (IO.FS.realPath f)).toString,
  i "%getenv" 1 (some 1) fun h as => do return match ← IO.getEnv (← s h (a as 0)) with | some v => .str v | none => nil,
  i "%app-path" 0 (some 0) fun _ _ => do return .str (← act "Finding this program" "" IO.appPath).toString,
  i "%cwd" 0 (some 0) fun _ _ => do return .str (← IO.Process.getCurrentDir).toString,
  i "%chdir" 1 (some 1) fun h as => do let f ← s h (a as 0); act "Setting current directory" f (IO.Process.setCurrentDir f); return nil,
  i "%now" 0 (some 0) fun _ _ => do return .int (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val,
  i "%mono" 0 (some 0) fun _ _ => do return .int (← IO.monoNanosNow),
  i "%sleep" 1 (some 1) fun h as => do IO.sleep (← lift (nat h (a as 0))).toUInt32; return nil,
  i "%rand" 1 (some 1) fun h as => do return .int (← IO.rand 0 ((← lift (nat h (a as 0))) - 1)),
  i "%seed" 1 (some 1) fun h as => do IO.setRandSeed (← lift (nat h (a as 0))); return nil,
  i "emacs-pid" 0 (some 0) fun _ _ => do return .int (← IO.Process.getPID).toNat,
  i "%exit" 1 (some 1) fun h as => do
    let _ ← (Trace.stop.toBaseIO : BaseIO _)
    let _ ← (Proc.cooked.toBaseIO : BaseIO _)
    (← IO.getStdout).flush; IO.Process.exit (← lift (int h (a as 0))).toNat.toUInt8,
  -- Program, arguments, input, directory, environment as (NAME . VALUE); result: (STATUS OUTPUT ERRORS)
  i "%process" 5 (some 5) fun h as => do
    let cmd ← s h (a as 0)
    let env ← environment h (a as 4)
    let inp ← if (a as 2).isNil then pure ByteArray.empty else raw h (a as 2)
    let dir ← s h (a as 3)
    let args ← strings h (a as 1)
    let (code, out, err) ← act "Searching for program" cmd (Proc.output cmd args dir env inp)
    return .list [.int code.toNat, .chars (decode out), .chars (decode err)],
  -- What a line for the shell prints.
  i "%ask" 1 (some 1) fun h as => do return .str (← act "Asking the shell" "" (Proc.ask (← s h (a as 0)))),
  i "%md5" 1 (some 1) fun h as => do return .str (Md5.digest (← raw h (a as 0))),
  -- The text in a file that gzip made.
  i "%gunzip" 1 (some 1) fun h as => do
    let f ← s h (a as 0)
    act "Opening input file" f do
      let c ← IO.Process.spawn { cmd := "/usr/bin/gzip", args := #["-dc", f], stdin := .null, stdout := .piped, stderr := .null }
      let b ← c.stdout.readBinToEnd
      let _ ← c.wait
      return .chars (decode b),
  -- Processes that go on beside the program; each has a number here.
  -- Program, arguments, directory, environment; result: (NUMBER . PID)
  i "%proc-start" 4 (some 4) fun h as => do
    let cmd ← s h (a as 0)
    let args ← strings h (a as 1); let dir ← s h (a as 2); let env ← environment h (a as 3)
    let (id, pid) ← act "Searching for program" cmd
      (Proc.start cmd args dir env)
    return .cons (.int id) (.int pid),
  -- What the output, or with 1 the errors, have brought: a string, t if they have ended, or nil.
  i "%proc-read" 2 (some 2) fun h as => do
    let some p ← Proc.get (← lift (nat h (a as 0))) | return .v .t
    let (b, ended) ← Proc.take (if (a as 1).toNat = 1 then p.err else p.out)
    return if ended then .v .t else if b.isEmpty then nil else .chars (decode b),
  i "%proc-code" 1 (some 1) fun h as => do
    return match ← act "Waiting for process" "" (Proc.poll (← lift (nat h (a as 0)))) with | some c => .int c.toNat | none => nil,
  -- Whether output may still come, or has come and nobody took it.
  i "%proc-rest" 1 (some 1) fun h as => do
    let some p ← Proc.get (← lift (nat h (a as 0))) | return nil
    return bool (!(← p.out.ended.get) || !(← p.out.buf.get).isEmpty),
  i "%proc-send" 2 (some 2) fun h as => do return bool (← Proc.send (← lift (nat h (a as 0))) (← raw h (a as 1))),
  i "%proc-close" 1 (some 1) fun h as => do Proc.close (← lift (nat h (a as 0))); return nil,
  i "%proc-forget" 1 (some 1) fun h as => do Proc.set (← lift (nat h (a as 0))) none; return nil
]

end PS
