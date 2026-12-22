import Cover.Semantics.Val

/-
# Values as text

How the tests hand values to the model and read its answers.  A value is a
sequence of words: `i-5`, `y110.105.108` (the symbol with these characters),
`s97` (the string "a"), `c`, a cons, followed by its car and its cdr, and for
an object the first letter of its kind and a number, as in `f3`.
-/

namespace Cover.Codec

/-- The characters of `s` as numbers. -/
def writeText (s : String) : String :=
  ".".intercalate (s.toList.map fun c => toString c.toNat)

def readText (s : String) : Option String :=
  if s.isEmpty then some ""
  else do
    let codes ← (s.splitOn ".").mapM String.toNat?
    pure (String.ofList (codes.map Char.ofNat))

def kinds : List (Char × Kind) := [
  ('f', .float), ('m', .marker), ('a', .array), ('r', .rawString),
  ('u', .uninterned), ('b', .buffer), ('w', .window), ('p', .process),
  ('o', .other)]

def writeKind (k : Kind) : String :=
  match kinds.find? (·.2 = k) with
  | some (c, _) => c.toString
  | none => "?"

def write : Val → String
  | .int i => s!"i{i}"
  | .sym s => s!"y{writeText s}"
  | .str s => s!"s{writeText s}"
  | .cons x y => s!"c {write x} {write y}"
  | .object k i => s!"{writeKind k}{i}"
  | .closure f x => s!"x{writeText f} {write x}"

/-- Read one value from `words`.  Each step takes a word, so their number is
fuel enough. -/
def readOne : Nat → List String → Option (Val × List String)
  | 0, _ | _, [] => none
  | fuel + 1, word :: rest =>
      let body := (word.drop 1).toString
      match word.toList.head? with
      | some 'i' => do pure (.int (← body.toInt?), rest)
      | some 'y' => do pure (.sym (← readText body), rest)
      | some 's' => do pure (.str (← readText body), rest)
      | some 'c' => do
          let (x, rest) ← readOne fuel rest
          let (y, rest) ← readOne fuel rest
          pure (.cons x y, rest)
      | some c => do pure (.object (← kinds.lookup c) (← body.toNat?), rest)
      | none => none

def readAll : Nat → List String → Option (List Val)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, words => do
      let (x, rest) ← readOne words.length words
      pure (x :: (← readAll fuel rest))

/-- The outcome of an evaluation. -/
def writeRes (r : Res Val) : String :=
  match r.run with
  | none => "endless"
  | some (.error .arith) => "arith-error"
  | some (.error (.outOfRange data)) => s!"args-out-of-range {write data}"
  | some (.error .outside) => "outside"
  | some (.error (.void n)) => s!"void-variable y{writeText n}"
  | some (.error (.raised s d)) => s!"raised {s} {write d}"
  | some (.error (.thrown t v)) => s!"thrown {write t} {write v}"
  | some (.error .deletedBuffer) => "deleted-buffer"
  | some (.error (.foreign f _)) => s!"foreign {f}"
  | some (.error (.wrongType p v)) => s!"wrong-type-argument {p} {write v}"
  | some (.ok v) => s!"ok {write v}"

/-- Answer a line `NAME ARGUMENT...` with the function of that name. -/
def answer (table : List (String × (List Val → Option (Res Val))))
    (line : String) : String :=
  match line.splitOn " " with
  | [] => "no function"
  | name :: words =>
      match table.lookup name, readAll words.length words with
      | none, _ => s!"no function {name}"
      | _, none => "unreadable arguments"
      | some f, some args =>
          match f args with
          | none => "wrong-number-of-arguments"
          | some r => writeRes r

end Cover.Codec
