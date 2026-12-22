import Cover.Semantics.Val

/-
# The primitives

Each definition follows what `emacs` does when the function is called, the
signal and its data included.  Nothing here is proved: that these definitions
match Emacs is what `test/cover-lean-tests.el` checks, on random and on
wrong-typed arguments.

The data of a signal is easy to get wrong.  A dotted list makes `length`,
`append` and `reverse` signal with its tail, but `nthcdr`, `member` and
`assoc` with the whole list.

The functions that take any number of arguments have a definition `...N` on a
list, and one on two arguments, the usual case, which is easier to reason
about.
-/

namespace Cover.Prim

/-! ## Tests -/

def null (x : Val) : Res Val := pure (ofBool (decide (x = .nil)))

def not (x : Val) : Res Val := null x

def consp : Val → Res Val
  | .cons _ _ => pure .t
  | _ => pure .nil

def atom : Val → Res Val
  | .cons _ _ => pure .nil
  | _ => pure .t

def listp : Val → Res Val
  | .cons _ _ => pure .t
  | x => null x

def integerp : Val → Res Val
  | .int _ => pure .t
  | _ => pure .nil

def stringp : Val → Res Val
  | .str _ | .object .rawString _ => pure .t
  | _ => pure .nil

def symbolp : Val → Res Val
  | .sym _ | .object .uninterned _ => pure .t
  | _ => pure .nil

def numberp : Val → Res Val
  | .int _ | .object .float _ => pure .t
  | _ => pure .nil

def equal (x y : Val) : Res Val := pure (ofBool (decide (x = y)))

/-- Whether identity is equality for this value. -/
def hasIdentity : Val → Bool
  | .int i => decide (-2 ^ 61 ≤ i ∧ i < 2 ^ 61)
  | .sym _ | .object .uninterned _ | .object .buffer _ | .object .window _
  | .object .process _ => true
  | _ => false

/-- `eq`.  What is not equal is not the same; what is equal may be. -/
def eq (x y : Val) : Res Val :=
  if x = y then
    if hasIdentity x then pure .t else throw .outside
  else pure .nil

/-! ## Lists -/

def cons (x y : Val) : Res Val := pure (.cons x y)

def list (xs : List Val) : Res Val := pure (ofList xs)

def car : Val → Res Val
  | .cons x _ => pure x
  | .nil => pure .nil
  | v => wrong "listp" v

def cdr : Val → Res Val
  | .cons _ y => pure y
  | .nil => pure .nil
  | v => wrong "listp" v

/-- `cadr`. -/
def cadr (x : Val) : Res Val := do car (← cdr x)

/-- `cddr`. -/
def cddr (x : Val) : Res Val := do cdr (← cdr x)

/-- `car-safe`. -/
def carSafe : Val → Res Val
  | .cons x _ => pure x
  | _ => pure .nil

/-- `cdr-safe`. -/
def cdrSafe : Val → Res Val
  | .cons _ y => pure y
  | _ => pure .nil

/-- Go `n` conses down `v`, a tail of `whole`. -/
def nthcdrFrom (whole : Val) : Nat → Val → Res Val
  | 0, v => pure v
  | n + 1, .cons _ y => nthcdrFrom whole n y
  | _ + 1, .nil => pure .nil
  | _ + 1, _ => wrong "listp" whole

def nthcdr (n v : Val) : Res Val :=
  match n with
  | .int i => nthcdrFrom v i.toNat v
  | n => wrong "integerp" n

/-- As the function is called.  Byte code signals with the tail instead of the
whole list when `n` runs past the end of a dotted one. -/
def nth (n v : Val) : Res Val := do car (← nthcdr n v)

/-- The elements of a list; a dotted one signals with its tail. -/
def elements : Val → Res (List Val)
  | .cons x y => do pure (x :: (← elements y))
  | .nil => pure []
  | v => wrong "listp" v

/-- The characters of a string, as Lisp sees them. -/
def characters (s : String) : List Val :=
  s.toList.map fun c => .int c.toNat

/-- The elements of a sequence. -/
def sequence : Val → Res (List Val)
  | .str s => pure (characters s)
  | .int i => wrong "sequencep" (.int i)
  | .sym s => if s = "nil" then pure [] else wrong "sequencep" (.sym s)
  | .object .array _ | .object .rawString _ | .closure _ _ => throw .outside
  | .object k i => wrong "sequencep" (.object k i)
  | v => elements v

def length (v : Val) : Res Val := do pure (.int (← sequence v).length)

/-- Put `xs` before `tail`. -/
def prepend (xs : List Val) (tail : Val) : Val := xs.foldr .cons tail

def append (x y : Val) : Res Val := do pure (prepend (← sequence x) y)

/-- The arguments before the last are sequences; the last is taken as it is. -/
def appendN : List Val → Res Val
  | [] => pure .nil
  | [x] => pure x
  | x :: xs => do
      let items ← sequence x
      let tail ← appendN xs
      pure (prepend items tail)

def reverse : Val → Res Val
  | .str s => pure (.str (String.ofList s.toList.reverse))
  | v => do pure (ofList (← sequence v).reverse)

/-- Look for `x` in `v`, a tail of `whole`. -/
def memberFrom (whole x : Val) : Val → Res Val
  | .cons y ys => if x = y then pure (.cons y ys) else memberFrom whole x ys
  | .nil => pure .nil
  | _ => wrong "listp" whole

def member (x v : Val) : Res Val := memberFrom v x v

/-- Look for the pair of `k` in `v`, a tail of `whole`.  What is not a pair is
skipped. -/
def assocFrom (whole k : Val) : Val → Res Val
  | .cons (.cons k' x) ys =>
      if k = k' then pure (.cons k' x) else assocFrom whole k ys
  | .cons _ ys => assocFrom whole k ys
  | .nil => pure .nil
  | _ => wrong "listp" whole

def assoc (k v : Val) : Res Val := assocFrom v k v

/-! ## Numbers -/

/-- The integer `v`, for a function that takes any number. -/
def toInt : Val → Res Int
  | .int i => pure i
  | .object .float _ | .object .marker _ => throw .outside
  | v => wrong "number-or-marker-p" v

/-- The quotient, truncated; a zero divisor signals. -/
def quotient (a b : Int) : Res Int :=
  if b = 0 then throw .arith else pure (a.tdiv b)

/-- Fold `f` over the arguments from the left.  Each is looked at when its turn
comes, so `(/ 1 0 'a)` divides by zero and never sees `a`. -/
def fold (f : Int → Int → Res Int) (a : Int) : List Val → Res Val
  | [] => pure (.int a)
  | x :: xs => do
      let b ← toInt x
      let c ← f a b
      fold f c xs

def add (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (.int (a + b))

def sub (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (.int (a - b))

def mul (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (.int (a * b))

def div (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  let c ← quotient a b
  pure (.int c)

def min (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (.int (Min.min a b))

def max (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (.int (Max.max a b))

def addN (xs : List Val) : Res Val := fold (fun a b => pure (a + b)) 0 xs

def mulN (xs : List Val) : Res Val := fold (fun a b => pure (a * b)) 1 xs

def subN : List Val → Res Val
  | [] => pure (.int 0)
  | [x] => do pure (.int (-(← toInt x)))
  | x :: xs => do fold (fun a b => pure (a - b)) (← toInt x) xs

/-- `(/)` has no meaning; the generator refuses it. -/
def divN : List Val → Res Val
  | [] => throw .arith
  | [x] => do
      let a ← toInt x
      let c ← quotient 1 a
      pure (.int c)
  | x :: xs => do fold quotient (← toInt x) xs

/-- `(min)` has no meaning; the generator refuses it. -/
def minN : List Val → Res Val
  | [] => throw .arith
  | x :: xs => do fold (fun a b => pure (Min.min a b)) (← toInt x) xs

/-- `(max)` has no meaning; the generator refuses it. -/
def maxN : List Val → Res Val
  | [] => throw .arith
  | x :: xs => do fold (fun a b => pure (Max.max a b)) (← toInt x) xs

/-- The result has the sign of the divisor. -/
def mod (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  if b = 0 then throw .arith else pure (.int (a.fmod b))

/-- The integer `v`, for a function that takes only integers. -/
def toInteger : Val → Res Int
  | .int i => pure i
  | .object .marker _ => throw .outside
  | v => wrong "integer-or-marker-p" v

/-- `%`: the result has the sign of the dividend. -/
def rem (x y : Val) : Res Val := do
  let a ← toInteger x
  let b ← toInteger y
  if b = 0 then throw .arith else pure (.int (a.tmod b))

/-- `1+`. -/
def succ (x : Val) : Res Val := do pure (.int ((← toInt x) + 1))

/-- `1-`. -/
def pred (x : Val) : Res Val := do pure (.int ((← toInt x) - 1))

/-- Compare two numbers. -/
def compare (p : Int → Int → Bool) (x y : Val) : Res Val := do
  let a ← toInt x
  let b ← toInt y
  pure (ofBool (p a b))

def lt : Val → Val → Res Val := compare fun a b => decide (a < b)
def le : Val → Val → Res Val := compare fun a b => decide (a ≤ b)
def gt : Val → Val → Res Val := compare fun a b => decide (a > b)
def ge : Val → Val → Res Val := compare fun a b => decide (a ≥ b)
def numEq : Val → Val → Res Val := compare fun a b => decide (a = b)

/-- Compare each argument with the next, up to the first pair that is not in
order.  One argument is in order whatever it is: `(< 'a)` is `t`. -/
def chain (p : Val → Val → Res Val) : List Val → Res Val
  | x :: y :: rest => do
      if truthy (← p x y) then chain p (y :: rest) else pure .nil
  | _ => pure .t

def ltN : List Val → Res Val := chain lt
def leN : List Val → Res Val := chain le
def gtN : List Val → Res Val := chain gt
def geN : List Val → Res Val := chain ge
def numEqN : List Val → Res Val := chain numEq

/-! ## Strings -/

/-- Whether `i` fits in a fixnum.  A few functions want one. -/
def isFixnum (i : Int) : Bool := decide (-2 ^ 61 ≤ i ∧ i < 2 ^ 61)

/-- Whether `i` is accepted as a place in a string of `size` characters, inside
it or not.  A place inside is a fixnum in Emacs, where no string is longer than
that.  A string of Lean may be, and is let through here, so that no theorem
needs a condition about strings that do not exist. -/
def isPlace (size : Nat) (i : Int) : Bool :=
  isFixnum i || decide (i.natAbs ≤ size)

/-- The character `v`.  Emacs has more of them than Unicode. -/
def toChar : Val → Res Char
  | .int i =>
      if i < 0 ∨ 0x3FFFFF < i then wrong "characterp" (.int i)
      else if i.toNat.isValidChar then pure (Char.ofNat i.toNat)
      else throw .outside
  | v => wrong "characterp" v

/-- The characters in a list of them. -/
def toChars : List Val → Res (List Char)
  | [] => pure []
  | x :: xs => do
      let c ← toChar x
      let cs ← toChars xs
      pure (c :: cs)

/-- One argument of `concat`.  A dotted list is noticed before what is in it. -/
def toText : Val → Res String
  | .str s => pure s
  | .int i => wrong "sequencep" (.int i)
  | .sym s => if s = "nil" then pure "" else wrong "sequencep" (.sym s)
  | .object .array _ | .object .rawString _ | .closure _ _ => throw .outside
  | .object k i => wrong "sequencep" (.object k i)
  | v => do pure (String.ofList (← toChars (← elements v)))

/-- The arguments of `concat` put together. -/
def texts : List Val → Res String
  | [] => pure ""
  | x :: xs => do
      let s ← toText x
      let rest ← texts xs
      pure (s ++ rest)

def concat (xs : List Val) : Res Val := do pure (.str (← texts xs))

/-- A bound of `substring` in a string of `size` characters: from the end when
it is negative, and `other` when it is `nil`. -/
def bound (size : Nat) (other : Int) : Val → Res Int
  | .int i =>
      if isPlace size i then pure (if i < 0 then i + size else i)
      else wrong "integerp" (.int i)
  | .nil => pure other
  | v => wrong "integerp" v

def substring (v start stop : Val) : Res Val :=
  match v with
  | .str s => do
      let size := s.toList.length
      let i ← bound size 0 start
      let j ← bound size size stop
      if 0 ≤ i ∧ i ≤ j ∧ j ≤ size then
        pure (.str (String.ofList ((s.toList.take j.toNat).drop i.toNat)))
      else throw (.outOfRange (ofList [v, start, stop]))
  | .object .array _ | .object .rawString _ | .closure _ _ => throw .outside
  | v => wrong "arrayp" v

/-- An array the model does not look into. -/
def isArray : Val → Bool
  | .object .array _ | .object .rawString _ | .closure _ _ => true
  | _ => false

/-- `aref`; strings are the only arrays it looks into. -/
def aref (v index : Val) : Res Val :=
  match index with
  | .int i =>
      if isArray v then throw .outside else
      if isPlace (match v with | .str s => s.toList.length | _ => 0) i then
        match v with
        | .str s =>
            if 0 ≤ i ∧ i < s.toList.length then
              pure (.int (s.toList[i.toNat]?.getD ' ').toNat)
            else throw (.outOfRange (ofList [v, index]))
        | v => wrong "arrayp" v
      else wrong "fixnump" index
  | v => wrong "fixnump" v

/-- The string `v`. -/
def toStr : Val → Res String
  | .str s => pure s
  | .object .rawString _ => throw .outside
  | v => wrong "stringp" v

/-- `string-prefix-p`.  It compares the lengths first, and those of lists as
well, so a list that is too long is no error. -/
def stringPrefix (x v : Val) : Res Val := do
  let n ← sequence x
  let m ← sequence v
  if m.length < n.length then pure .nil else
    let a ← toStr x
    let b ← toStr v
    pure (ofBool (a.toList.isPrefixOf b.toList))

/-- `string-suffix-p`; it measures its second argument first. -/
def stringSuffix (x v : Val) : Res Val := do
  let m ← sequence v
  let n ← sequence x
  if m.length < n.length then pure .nil else
    let a ← toStr x
    let b ← toStr v
    pure (ofBool (a.toList.isSuffixOf b.toList))

/-- A string, or the name of a symbol. -/
def toName : Val → Res String
  | .str s => pure s
  | .sym s => pure s
  | .object .rawString _ | .object .uninterned _ => throw .outside
  | v => wrong "stringp" v

/-- `string=`. -/
def stringEq (x y : Val) : Res Val := do
  let a ← toName x
  let b ← toName y
  pure (ofBool (decide (a = b)))

/-- `string-empty-p`. -/
def stringEmpty (x : Val) : Res Val := stringEq x (.str "")

/-- `make-string`. -/
def makeString (n c : Val) : Res Val :=
  match n with
  | .int i =>
      if 0 ≤ i ∧ isFixnum i then do
        let c ← toChar c
        pure (.str (String.ofList (List.replicate i.toNat c)))
      else wrong "wholenump" n
  | n => wrong "wholenump" n

/-! ## Functions that take a function

Emacs measures the sequence before the first call, so a dotted list signals
whatever the function does. -/

/-- Call `f` on each of the values, in order. -/
def mapped (f : Val → Res Val) : List Val → Res (List Val)
  | [] => pure []
  | x :: xs => do
      let y ← f x
      let ys ← mapped f xs
      pure (y :: ys)

def mapcar (f : Val → Res Val) (v : Val) : Res Val := do
  pure (ofList (← mapped f (← sequence v)))

/-- Those of the values for which `f` is not `nil`. -/
def filtered (f : Val → Res Val) : List Val → Res (List Val)
  | [] => pure []
  | x :: xs => do
      let y ← f x
      let ys ← filtered f xs
      pure (if truthy y then x :: ys else ys)

/-- `seq-filter`. -/
def seqFilter (f : Val → Res Val) (v : Val) : Res Val := do
  pure (ofList (← filtered f (← sequence v)))

/-- The first of the values for which `f` is not `nil`. -/
def found (f : Val → Res Val) : List Val → Res Val
  | [] => pure .nil
  | x :: xs => do if truthy (← f x) then pure x else found f xs

/-- `seq-find`. -/
def seqFind (f : Val → Res Val) (v : Val) : Res Val := do
  found f (← sequence v)

/-- The first result of `f` that is not `nil`. -/
def someOf (f : Val → Res Val) : List Val → Res Val
  | [] => pure .nil
  | x :: xs => do
      let y ← f x
      if truthy y then pure y else someOf f xs

/-- `seq-some`. -/
def seqSome (f : Val → Res Val) (v : Val) : Res Val := do
  someOf f (← sequence v)

/-! ## The table

What the generator calls each Lisp function, runnable by name.  The conformance
test asks for its names, so a primitive that is not tested is noticed. -/

/-- A primitive of one argument. -/
def fn1 (f : Val → Res Val) : List Val → Option (Res Val)
  | [x] => some (f x)
  | _ => none

/-- A primitive of two arguments. -/
def fn2 (f : Val → Val → Res Val) : List Val → Option (Res Val)
  | [x, y] => some (f x y)
  | _ => none

/-- A primitive of `least` or more arguments: `f` for two, `g` otherwise. -/
def fnN (least : Nat) (f : Val → Val → Res Val) (g : List Val → Res Val) :
    List Val → Option (Res Val)
  | [x, y] => some (f x y)
  | xs => if xs.length < least then none else some (g xs)

/-- `substring`, whose bounds may be left out. -/
def substringN : List Val → Option (Res Val)
  | [v] => some (substring v .nil .nil)
  | [v, i] => some (substring v i .nil)
  | [v, i, j] => some (substring v i j)
  | _ => none

def table : List (String × (List Val → Option (Res Val))) := [
  ("null", fn1 null), ("not", fn1 not), ("consp", fn1 consp),
  ("atom", fn1 atom), ("listp", fn1 listp), ("integerp", fn1 integerp),
  ("stringp", fn1 stringp), ("symbolp", fn1 symbolp),
  ("numberp", fn1 numberp), ("equal", fn2 equal), ("eq", fn2 eq),
  ("cons", fn2 cons), ("list", fun xs => some (list xs)),
  ("car", fn1 car), ("cdr", fn1 cdr), ("nth", fn2 nth),
  ("nthcdr", fn2 nthcdr), ("length", fn1 length),
  ("append", fnN 0 append appendN), ("reverse", fn1 reverse),
  ("member", fn2 member), ("assoc", fn2 assoc),
  ("+", fnN 0 add addN), ("-", fnN 0 sub subN), ("*", fnN 0 mul mulN),
  ("/", fnN 1 div divN), ("mod", fn2 mod), ("%", fn2 rem),
  ("1+", fn1 succ), ("1-", fn1 pred),
  ("<", fnN 1 lt ltN), ("<=", fnN 1 le leN), (">", fnN 1 gt gtN),
  (">=", fnN 1 ge geN), ("=", fnN 1 numEq numEqN),
  ("min", fnN 1 min minN), ("max", fnN 1 max maxN),
  ("cadr", fn1 cadr), ("cddr", fn1 cddr), ("car-safe", fn1 carSafe),
  ("cdr-safe", fn1 cdrSafe), ("concat", fun xs => some (concat xs)),
  ("substring", substringN), ("aref", fn2 aref),
  ("string-prefix-p", fn2 stringPrefix), ("string-suffix-p", fn2 stringSuffix),
  ("string=", fn2 stringEq), ("string-equal", fn2 stringEq),
  ("string-empty-p", fn1 stringEmpty), ("make-string", fn2 makeString)]

end Cover.Prim
