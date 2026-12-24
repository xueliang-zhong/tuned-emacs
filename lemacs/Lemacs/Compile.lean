import Lemacs.Ops
import Lemacs.Print
/-!
# From forms to code

`analyze` turns a macro-expanded form into an `Exp` whose variables are numbered, and finds
out which variables closures capture and which are assigned.  A variable that is both lives
in a box; every other one is copied into the closures that use it.  `gen` emits instructions
and keeps track of the stack depth, so local variables are addressed directly.
-/

open Heap

inductive Exp
  | const (v : Val)
  | ref (x : Nat)
  | set (x : Nat) (e : Exp)
  | gref (s : Val)
  | gset (s : Val) (e : Exp)
  | ite (c t e : Exp)
  | seq (es : List Exp)
  | prog1 (e : Exp) (es : List Exp)
  | while_ (c : Exp) (b : List Exp)
  | and_ (es : List Exp)
  | or_ (es : List Exp)
  /-- Bind in parallel; `inr s` binds the special variable `s`. -/
  | let_ (bs : List ((Nat ⊕ Val) × Exp)) (body : List Exp)
  /-- `src`, unless empty, is what the function keeps of its source; `vars` are the lexical
  variables around it, the innermost first. -/
  | lam (arglist : Val) (src : List Val) (vars : List (Val × Nat)) (req opt : Nat) (rest : Bool) (params : List (Nat ⊕ Val)) (body : List Exp)
  | call (f : Exp) (args : List Exp)
  | op1 (o : Op1) (a : Exp)
  | op2 (o : Op2) (a b : Exp)
  | catch_ (tag : Exp) (body : List Exp)
  | cond_ (x : Option (Nat ⊕ Val)) (body : Exp) (success : List (List Exp)) (hs : List (Val × List Exp))
  | unwind (body : Exp) (cleanup : Exp)
deriving Inhabited

namespace Compile

structure Var where
  sym : Val
  id : Nat
  depth : Nat

structure St where
  captured : Array Bool := #[]
  assigned : Array Bool := #[]

abbrev A := StateT St (Except Err)

def err (s : String) (v : Val) : A α := throw ⟨"error", [.str s, .v v]⟩

variable (h : Heap)

def isSpecial (s : Val) : Bool := match h.get s with | .sym _ _ _ _ fl => fl &&& 1 != 0 | _ => false
def isKeyword (s : Val) : Bool := (h.name s).startsWith ":" && h.isSym s
def list (v : Val) : List Val := (h.walk v).elems.toList

/-- The environment of a form: lexical variables, lambda depth, and whether binding is lexical. -/
structure Env where
  vars : List Var := []
  depth : Nat := 0
  lexical : Bool := true

def fresh : A Nat := modifyGet fun s => (s.captured.size, { captured := s.captured.push false, assigned := s.assigned.push false })

def bind1 (env : Env) (s : Val) (always : Bool := false) : A ((Nat ⊕ Val) × Env) := do
  if !h.isSym s || s.isNil || s == .t then throw (.wrongType "symbolp" s)
  if env.lexical && (always || !isSpecial h s) then
    let id ← fresh
    return (.inl id, { env with vars := ⟨s, id, env.depth⟩ :: env.vars })
  else return (.inr (h.real s), { env with vars := env.vars.filter (·.sym != s) })

def lookupVar (env : Env) (s : Val) (assign : Bool) : A (Option Nat) := do
  match env.vars.find? (·.sym == s) with
  | none => return none
  | some v =>
    if v.depth != env.depth then modify fun st => { st with captured := st.captured.setIfInBounds v.id true }
    if assign then modify fun st => { st with assigned := st.assigned.setIfInBounds v.id true }
    return some v.id

def op1Of (s : Val) : Option Op1 :=
  if s == S.car then some .car else if s == S.cdr then some .cdr else if s == S.null || s == S.not then some .not
  else if s == S.consp then some .consp else if s == S.symbolp then some .symbolp else if s == S.stringp then some .stringp
  else if s == S.integerp then some .integerp else if s == S.listp then some .listp else if s == S.add1 then some .add1
  else if s == S.sub1 then some .sub1 else if s == S.carSafe then some .carSafe else if s == S.cdrSafe then some .cdrSafe
  else none
def op2Of (s : Val) : Option Op2 :=
  if s == S.cons then some .cons else if s == S.eq then some .eq else if s == S.plus then some .add
  else if s == S.minus then some .sub else if s == S.times then some .mul else if s == S.lt then some .lt
  else if s == S.le then some .le else if s == S.gt then some .gt else if s == S.ge then some .ge
  else if s == S.numEq then some .numEq else if s == S.setcar then some .setcar else if s == S.setcdr then some .setcdr
  else if s == S.nth then some .nth else if s == S.nthcdr then some .nthcdr else if s == S.memq then some .memq
  else if s == S.assq then some .assq else if s == S.aref then some .aref else if s == S.elt then some .elt else none

mutual
def analyze : (fuel : Nat) → (env : Env) → (f : Val) → A Exp
  | 0, _, _ => throw ⟨"excessive-lisp-nesting", [.int 0]⟩
  | fuel + 1, env, f => do
    match h.get f with
    | .sym n _ _ _ _ =>
      if f.isNil || f == .t || n.startsWith ":" then return .const f
      match ← lookupVar env f false with
      | some x => return .ref x
      | none => return .gref (h.real f)
    | .cons hd tl =>
      let args := list h tl
      let body (env : Env) (l : List Val) := l.mapM (analyze fuel env)
      let first := args.headD .nil
      let rest := args.drop 1
      if hd == S.quote then
        if args.length ≠ 1 then throw ⟨"wrong-number-of-arguments", [.v hd, .int args.length]⟩
        return .const first
      else if hd == S.function then
        match h.get first with
        | .cons l r => if l == S.lambda then lambda fuel env r else return .const first
        | _ => return .const first
      else if hd == S.lambda then lambda fuel env tl
      else if hd == S.progn then return .seq (← body env args)
      else if hd == S.if_ then
        return .ite (← analyze fuel env first) (← analyze fuel env (rest.headD .nil)) (.seq (← body env (rest.drop 1)))
      else if hd == S.setq then
        if args.length % 2 = 1 then throw ⟨"wrong-number-of-arguments", [.v hd, .int args.length]⟩
        return .seq (← setqs fuel env args)
      else if hd == S.let_ then
        let mut bs := []
        let mut env' := env
        for b in list h first do
          let (s, e) ← match h.get b with
            | .cons s r => do
              let r := list h r
              if r.length > 1 then err "`let' bindings can have only one value-form" b
              pure (s, ← analyze fuel env (r.headD .nil))
            | _ => pure (b, Exp.const .nil)
          let (v, env2) ← bind1 h env' s
          env' := env2
          bs := (v, e) :: bs
        return .let_ bs.reverse (← body env' rest)
      else if hd == S.letStar then letStar fuel env (list h first) rest
      else if hd == S.while then return .while_ (← analyze fuel env first) (← body env rest)
      else if hd == S.and then if args.isEmpty then return .const .t else return .and_ (← body env args)
      else if hd == S.or then if args.isEmpty then return .const .nil else return .or_ (← body env args)
      else if hd == S.cond then conds fuel env args
      else if hd == S.prog1 then return .prog1 (← analyze fuel env first) (← body env rest)
      else if hd == S.catch_ then return .catch_ (← analyze fuel env first) (← body env rest)
      else if hd == S.unwindProtect then
        let b ← analyze fuel env first
        let c ← body { env with depth := env.depth + 1 } rest
        return .unwind b (.lam .nil [] [] 0 0 false [] c)
      else if hd == S.conditionCase then
        let b ← analyze fuel env (rest.headD .nil)
        let (x, env') ← if first.isNil then pure (none, env) else do
          let (x, e) ← bind1 h env first; pure (some x, e)
        let mut hs := []
        let mut success := []
        for c in rest.drop 1 do
          if c.isNil then continue
          match h.get c with
          | .cons cs r =>
            let forms ← body env' (list h r)
            if h.name cs == ":success" then success := [forms] else hs := (cs, forms) :: hs
          | _ => err "Invalid condition handler" c
        return .cond_ x b success hs.reverse
      else if hd == S.interactive || hd == S.declare then return .const .nil
      else if hd == S.funcall && !args.isEmpty then
        return .call (← analyze fuel env first) (← body env rest)
      else if h.isSym hd then
        let as ← body env args
        match as, op1Of hd, op2Of hd with
        | [a], some o, _ => return .op1 o a
        | [a, b], _, some o => return .op2 o a b
        | a :: b :: c, _, some .add => return (b :: c).foldl (.op2 .add) a
        | a :: b :: c, _, some .mul => return (b :: c).foldl (.op2 .mul) a
        | a :: b :: c, _, some .sub => return (b :: c).foldl (.op2 .sub) a
        | _, _, _ => return .call (.const hd) as
      else
        match h.get hd with
        | .cons l r =>
          if l == S.lambda then return .call (← lambda fuel env r) (← body env args)
          else return .call (.const hd) []
        | _ => return .call (.const hd) []
    | _ => return .const f

def setqs (fuel : Nat) (env : Env) : List Val → A (List Exp)
  | s :: e :: r => do
    let e ← analyze fuel env e
    if !h.isSym s then throw (.wrongType "symbolp" s)
    let one ← match ← lookupVar env s true with
      | some x => pure (.set x e)
      | none => if s.isNil || s == .t || isKeyword h s then
          -- An error when it runs, not when it is compiled.
          pure (.call (.const S.set) [.const s, e]) else pure (.gset (h.real s) e)
    return one :: (← setqs fuel env r)
  | _ => return []

def letStar (fuel : Nat) (env : Env) : List Val → List Val → A Exp
  | [], body => do return .seq (← body.mapM (analyze fuel env))
  | b :: bs, body => do
    let (s, e) ← match h.get b with
      | .cons s r => pure (s, ← analyze fuel env ((list h r).headD .nil))
      | _ => pure (b, Exp.const .nil)
    let (v, env') ← bind1 h env s
    return .let_ [(v, e)] [← letStar fuel env' bs body]

def conds (fuel : Nat) (env : Env) : List Val → A Exp
  | [] => return .const .nil
  | c :: cs => do
    let l := list h c
    if l.headD .nil == .t && l.length > 1 then return .seq (← (l.drop 1).mapM (analyze fuel env))
    let test ← analyze fuel env (l.headD .nil)
    let rest ← conds fuel env cs
    match l.drop 1 with
    | [] => return .or_ [test, rest]
    | b => return .ite test (.seq (← b.mapM (analyze fuel env))) rest

/-- `(ARGS . BODY)` -/
def lambda (fuel : Nat) (env : Env) (f : Val) : A Exp := do
  match h.get f with
  | .cons args b =>
    let around := env.vars.map fun v => (v.sym, v.id)
    let lexical := env.lexical
    let mut env := { env with depth := env.depth + 1 }
    let mut req := 0
    let mut opt := 0
    let mut rest := false
    let mut mode := 0
    let mut params := []
    if (h.walk args).tail != .nil then throw ⟨"invalid-function", [.cons (.sym "lambda") (.v f)]⟩
    for a in list h args do
      if a == S.optional then mode := 1
      else if a == S.rest then mode := 2
      else
        let (v, env') ← bind1 h env a true
        env := env'
        params := v :: params
        if mode = 0 then req := req + 1 else if mode = 1 then opt := opt + 1 else rest := true
    -- A documentation string and declarations are not code.
    let forms := list h b
    -- `(%src BODY DOC INTERACTIVE EXPANDED)`.  Within lexical variables a function shows its
    -- expanded body.
    let mark := match h.get (forms.headD .nil) with
      | .cons a l => if h.isSym a && h.name a == "%src" then list h l else []
      | _ => []
    let forms := if mark.isEmpty then forms else forms.drop 1
    let src := match mark with
      | [body, doc, inter, full] =>
        let (spec, how) := match h.get inter with
          | .cons _ l => ((list h l).headD .nil, 2)
          | _ => (.nil, 0)
        [args, if body == .t || !around.isEmpty then full else body, doc, spec, .ofNat (how + if lexical then 1 else 0)]
      | _ => []
    let forms := if forms.length > 1 && h.isStr (forms.headD .nil) then forms.drop 1 else forms
    let forms := forms.filter fun x => match h.get x with
      | .cons a _ => !(a == S.interactive || a == S.declare)
      | _ => true
    return .lam args src (if src.isEmpty then [] else around) req opt rest params.reverse (← forms.mapM (analyze fuel env))
  | _ => throw ⟨"invalid-function", [.cons (.sym "lambda") (.v f)]⟩
end

/-! ## Code generation -/

/-- A constant: a value, or code still to be put into the heap. -/
inductive K
  | val (v : Val)
  | code (is : Array Instr) (ks : List K) (req opt : Nat) (rest hint : Bool)
  | vec (vs : List K)
deriving Inhabited

/-- State of the function being emitted. -/
structure G where
  is : Array Instr := #[]
  ks : Array K := #[]
  /-- Captured variables, in the order of the closure's slots. -/
  caps : Array Nat := #[]
  /-- Stack slot of each variable of this function. -/
  env : List (Nat × Nat) := []

abbrev GenM := StateM G

def emit (i : Instr) : GenM Unit := modify fun g => { g with is := g.is.push i }
def here : GenM Nat := return (← get).is.size
/-- Emit a jump whose target is not known yet. -/
def hole : GenM Nat := do let n ← here; emit .halt; return n
def patch (at_ : Nat) (i : Instr) : GenM Unit := modify fun g => { g with is := g.is.setIfInBounds at_ i }

def kval (v : Val) : GenM Nat := do
  let g ← get
  match g.ks.findIdx? (fun | .val w => w == v | _ => false) with
  | some i => return i
  | none => set { g with ks := g.ks.push (.val v) }; return g.ks.size
def kcode (k : K) : GenM Nat := modifyGet fun g => (g.ks.size, { g with ks := g.ks.push k })

variable (boxed : Nat → Bool)

/-- Where a variable is: a slot of this frame, or a captured value. -/
def place (x : Nat) : GenM Cap := do
  let g ← get
  match g.env.lookup x with
  | some i => return .slot i
  | none => match g.caps.findIdx? (· == x) with
    | some i => return .cap i
    | none => set { g with caps := g.caps.push x }; return .cap g.caps.size

def slotOf (x : Nat) (i : Nat) : GenM Unit := modify fun g => { g with env := (x, i) :: g.env }

/-- Undo the binding of names, not of slots. -/
def keepEnv (f : GenM α) : GenM α := do
  let env := (← get).env
  let r ← f
  modify fun g => { g with env := env }
  return r

/-- A local variable in a slot without a box can be an operand. -/
def operand (e : Exp) : GenM (Option Nat) := do
  match e with
  | .ref x => if boxed x then return none else return (← get).env.lookup x
  | _ => return none

/-- Values are in the slots from `d` on: box what needs a box, bind the special variables. -/
def bindAll (d : Nat) (xs : List (Nat ⊕ Val)) : GenM Nat := do
  let mut i := d
  let mut m := 0
  for x in xs do
    match x with
    | .inl x => slotOf x i; if boxed x then emit (.box i)
    | .inr _ => pure ()
    i := i + 1
  i := d
  for x in xs do
    match x with
    | .inl _ => pure ()
    | .inr s => emit (.dbind i (← kval s)); m := m + 1
    i := i + 1
  return m
/-- Integer code that calls one function, with as many arguments as it takes itself, twice or more. -/
def hint (is : Array Instr) (ks : Array K) (req : Nat) (simple : Bool) : Bool :=
  simple && is.all (fun
    | .const _ | .loc _ | .locConst2 .. | .locLoc2 .. | .locOp1 .. | .op1 _ | .op2 _ | .jnil _ | .jmp _ | .ret => true
    | .call n => n == req | _ => false) &&
  (is.filter fun | .call _ => true | _ => false).size ≥ 2 &&
  ((ks.extract 1 ks.size).filter fun | .val v => !v.isInt | _ => true).size == 1

mutual
/-- Emit code for `e` with `d` values in the frame.  With `v` it leaves its value on top. -/
def gen (v : Bool) (d : Nat) : Exp → GenM Unit
  | .const c => do if v then emit (.const (← kval c))
  | .ref x => do
    if v then match ← place x with
      | .slot i => emit (if boxed x then .locBox i else .loc i)
      | .cap i => emit (if boxed x then .capBox i else .cap i)
  | .set x e => do
    gen true d e
    match ← place x with
    | .slot i =>
      if !v && !boxed x then emit (.storeLoc i) else
      emit (if boxed x then .setLocBox i else .setLoc i)
      if !v then emit .pop
    | .cap i => emit (.setCapBox i); if !v then emit .pop
  | .gref s => do emit (.gref (← kval s)); if !v then emit .pop
  | .gset s e => do gen true d e; emit (.gset (← kval s)); if !v then emit .pop
  | .ite c t e => do
    let no ← test d c
    gen v d t
    let done ← hole
    no (← here)
    gen v d e
    patch done (.jmp (← here))
  | .seq es => genSeq v d es
  | .prog1 e es => do gen v d e; genVoid (if v then d + 1 else d) es
  | .while_ c b => do
    let top ← here
    let no ← test d c
    genVoid d b
    emit (.jmp top)
    no (← here)
    if v then emit (.const (← kval .nil))
  | .and_ es => do
    let outs ← genAnd d es
    outs.forM fun o => do patch o (.jnilKeep (← here))
    if !v then emit .pop
  | .or_ es => do
    let outs ← genAnd d es
    outs.forM fun o => do patch o (.jnnKeep (← here))
    if !v then emit .pop
  | .let_ bs body => keepEnv do
    genInits d bs
    let k := bs.length
    let m ← bindAll boxed d (bs.map (·.1))
    genSeq v (d + k + 5 * m) body
    if m > 0 then
      if !v then emit (.const (← kval .nil))
      emit (.unbind m)
      if k > 0 then emit (.slide k)
      if !v then emit .pop
    else if v && k > 0 then emit (.slide k)
    else if !v then (List.range k).forM fun _ => emit .pop
  | .lam args src vars req opt rest params body => do
    if v then
      let outer ← get
      let np := req + opt + (if rest then 1 else 0)
      let inner : GenM Unit := do
        let _ ← if src.isEmpty then kval args else kcode (.vec [])
        let m ← bindAll boxed 0 params
        genSeq true (np + 2 + 5 * m) body
        if m > 0 then emit (.unbind m)
        emit .ret
      let ((), g) := inner.run {}
      set outer
      let caps ← g.caps.mapM fun x => place x
      let ks := if src.isEmpty then g.ks else
        let seen := vars.filterMap fun (s, x) => (g.caps.findIdx? (· == x)).map fun i =>
          [K.val s, K.val (.ofNat (2 * i + if boxed x then 1 else 0))]
        g.ks.setIfInBounds 0 (.vec (src.map .val ++ seen.flatten))
      let k ← kcode (.code g.is ks.toList req opt rest (hint g.is g.ks req (opt == 0 && !rest && params.all (·.isLeft))))
      if caps.isEmpty then emit (.const k) else emit (.clos k caps)
  | .call f args => do
    gen true d f
    genArgs (d + 1) args
    emit (.call args.length)
    if !v then emit .pop
  | .op1 o a => do
    match ← operand boxed a with
    | some i => emit (.locOp1 i o)
    | none => gen true d a; emit (.op1 o)
    if !v then emit .pop
  | .op2 o a b => do
    let known := match b with | .const c => some c | _ => none
    -- Only what the fused instructions do without the heap is worth fusing.
    let fuse := match o with | .add | .sub | .mul | .lt | .le | .gt | .ge | .numEq | .eq => true | _ => false
    let first ← if fuse then operand boxed a else pure none
    match first, known, ← operand boxed b with
    | some i, some c, _ => emit (.locConst2 i (← kval c) o)
    | some i, none, some j => emit (.locLoc2 i j o)
    | _, _, _ => gen true d a; gen true (d + 1) b; emit (.op2 o)
    if !v then emit .pop
  | .catch_ tag body => do
    gen true d tag
    let l ← hole
    genSeq true (d + 5) body
    emit .popHandler
    patch l (.pushCatch (← here))
    if !v then emit .pop
  | .unwind body cleanup => do
    gen true d cleanup
    emit .pushUnwind
    gen true (d + 5) body
    emit .popUnwind
    emit (.call 0)
    emit .pop
    if !v then emit .pop
  | .cond_ x body success hs => do
    let n := hs.length
    let holes ← pushConds d (hs.map (·.1)).reverse
    gen true (d + 5 * n) body
    (List.range n).forM fun _ => emit .popHandler
    succeed d x success
    let done ← hole
    -- `holes` lists the innermost entry first, which is the first clause.
    let outs ← handlers d x n holes hs
    let e ← here
    patch done (.jmp e)
    outs.forM fun o => patch o (.jmp e)
    if !v then emit .pop
termination_by e => (sizeOf e, 0)

/-- Emit a test; the result patches the jump taken when it fails. -/
def test (d : Nat) (c : Exp) : GenM (Nat → GenM Unit) := do
  match c with
  | .op1 .not a => do
    gen true d a
    let j ← hole
    return fun t => patch j (.jnn t)
  | c =>
    match ← operand boxed c with
    | some i => let j ← hole; return fun t => patch j (.jlocNil i t)
    | none => gen true d c; let j ← hole; return fun t => patch j (.jnil t)
termination_by (sizeOf c, 1)

def genSeq (v : Bool) (d : Nat) : List Exp → GenM Unit
  | [] => do if v then emit (.const (← kval .nil))
  | [e] => gen v d e
  | e :: es => do gen false d e; genSeq v d es
termination_by es => (sizeOf es, 0)

def genVoid (d : Nat) : List Exp → GenM Unit
  | [] => pure ()
  | e :: es => do gen false d e; genVoid d es
termination_by es => (sizeOf es, 0)

def genArgs (d : Nat) : List Exp → GenM Unit
  | [] => pure ()
  | e :: es => do gen true d e; genArgs (d + 1) es
termination_by es => (sizeOf es, 0)

def genInits (d : Nat) : List ((Nat ⊕ Val) × Exp) → GenM Unit
  | [] => pure ()
  | (_, e) :: es => do gen true d e; genInits (d + 1) es
termination_by es => (sizeOf es, 0)

/-- The parts of `and` and `or`; every part but the last ends in a hole. -/
def genAnd (d : Nat) : List Exp → GenM (List Nat)
  | [] => return []
  | [e] => do gen true d e; return []
  | e :: es => do gen true d e; let j ← hole; return j :: (← genAnd d es)
termination_by es => (sizeOf es, 0)

/-- Bind the value on top to the variable of a `condition-case`, and run `body`. -/
def handler (d : Nat) (x : Option (Nat ⊕ Val)) (body : List Exp) : GenM Unit := keepEnv do
  let m ← bindAll boxed d (match x with | some x => [x] | none => [])
  genSeq true (d + 1 + 5 * m) body
  if m > 0 then emit (.unbind m)
  emit (.slide 1)
termination_by (sizeOf body, 1)

def succeed (d : Nat) (x : Option (Nat ⊕ Val)) : List (List Exp) → GenM Unit
  | [] => pure ()
  | b :: _ => handler d x b
termination_by bs => (sizeOf bs, 0)

def handlers (d : Nat) (x : Option (Nat ⊕ Val)) : (n : Nat) → List Nat → List (Val × List Exp) → GenM (List Nat)
  | n + 1, j :: js, (c, b) :: hs => do
    patch j (.pushCond (← here))
    -- The entries of the later clauses are still on the stack.
    (List.range n).forM fun _ => emit .popHandler
    handler d x b
    let done ← hole
    let _ := c
    return done :: (← handlers d x n js hs)
  | _, _, _ => return []
termination_by _ _ hs => (sizeOf hs, 0)

def pushConds (d : Nat) : List Val → GenM (List Nat)
  | [] => return []
  | c :: cs => do
    emit (.const (← kval c))
    let j ← hole
    return (← pushConds (d + 5) cs) ++ [j]
end

/-- Put code and its constants into the heap. -/
def install (h : Heap) : K → After h
  | .val v => if s : h.Safe v then ⟨(h, v), .refl h, s⟩ else ⟨(h, .nil), .refl h, h.safe_nil⟩
  | .code is ks req opt rest hint =>
    let ⟨h1, a, l1, s1⟩ := all h ks #[] (AllSafe.empty h)
    let r := h1.mk (.clos { is, ks := a, req, opt, rest, hint } #[]) (by
      rintro c (hc | hc); exacts [s1 c hc, by simp at hc]) rfl
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩
  | .vec vs =>
    let ⟨h1, a, l1, s1⟩ := all h vs #[] (AllSafe.empty h)
    let r := h1.mk (.vec a) s1 rfl
    ⟨r.1, l1.trans r.2.1.le, r.2.2.1⟩
where
  all (h : Heap) : List K → (acc : Array Val) → h.AllSafe acc →
      (h' : Heap) ×' (a : Array Val) ×' (_ : Le h h') ×' h'.AllSafe a
    | [], acc, s => ⟨h, acc, .refl h, s⟩
    | k :: ks, acc, s =>
      let ⟨(h1, x), l1, s1⟩ := install h k
      let ⟨h2, a, l2, s2⟩ := all h1 ks (acc.push x) ((s.mono l1).push s1)
      ⟨h2, a, l1.trans l2, s2⟩

/-- Compile a form to a function without arguments. -/
def compile (h : Heap) (form : Val) (lexical : Bool) : Out h :=
  match (analyze h 4000 { lexical, depth := 1 } form).run {} with
  | .error e => e.raise
  | .ok (e, st) =>
    let boxed (x : Nat) : Bool := st.captured.getD x false && st.assigned.getD x false
    let ((), g) := (gen boxed true 0 (.lam .nil [] [] 0 0 false [] [e])).run {}
    match g.ks.back? with
    | some k => .ofAfter (install h k)
    | none => (Err.msg "Nothing to compile").raise

end Compile
