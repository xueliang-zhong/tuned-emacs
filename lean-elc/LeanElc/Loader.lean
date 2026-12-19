import Lean
import LeanElc.Semantics.Run

namespace LeanElc

structure LoadedFunc where
  name       : String
  code       : Code
  sourceHash : Option String := none
deriving Repr

structure LoadedFile where
  emacsVersion : String
  functions    : Array LoadedFunc
  state        : State
deriving Repr

namespace Loader

private instance : Inhabited Lean.Json := ⟨Lean.Json.null⟩

def getField (j : Lean.Json) (k : String) : Except String Lean.Json := Lean.Json.getObjVal? j k

def asStr (j : Lean.Json) : Except String String := Lean.Json.getStr? j
def asNat (j : Lean.Json) : Except String Nat := Lean.Json.getNat? j
def asArr (j : Lean.Json) : Except String (Array Lean.Json) := Lean.Json.getArr? j

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexBytes (s : String) : Except String ByteArray :=
  let cs := s.toList
  let rec go : List Char → List UInt8 → Except String (List UInt8)
    | [], acc => .ok acc.reverse
    | hi :: lo :: rest, acc =>
        match hexDigit hi, hexDigit lo with
        | some h, some l =>
            let b := UInt8.ofNat (h * 16 + l)
            go rest (b :: acc)
        | _, _ => .error s!"bad hex byte in {s}"
    | _, _ => .error s!"odd-length hex string {s}"
  match go cs [] with
  | .ok bs => .ok (ByteArray.mk bs.toArray)
  | .error e => .error e

/-- Parse a simple decimal float literal (the exporter emits `number-to-string`). -/
def parseFloatDecimal? (s : String) : Option Float :=
  let chars := s.toList
  let neg := match chars with | '-' :: _ => true | _ => false
  let chars := if neg then chars.drop 1 else chars
  let digits := chars.filter (fun c => '0' ≤ c && c ≤ '9')
  let dotIdx := chars.findIdx? (fun c => c == '.')
  let fracLen := match dotIdx with
    | some i => chars.length - i - 1
    | none => 0
  let mStr := String.ofList digits
  match mStr.toNat? with
  | none => none
  | some m => some (Float.ofScientific m neg fracLen)

structure ResolveState where
  st       : State
  objs     : Array Lean.Json
  resolved : Array (Option Val)

abbrev ResM := Except String

mutual

partial def resolveObj (fuel : Nat) (id : Nat) (rs : ResolveState)
    : ResM (Val × ResolveState) :=
  if h : id < rs.resolved.size then
    match rs.resolved[id] with
    | some v => .ok (v, rs)
    | none =>
        if fuel == 0 then .error s!"object reference cycle or depth exceeded at {id}"
        else if id < rs.objs.size then
          resolveDesc (fuel - 1) id rs.objs[id]! rs
        else .error s!"object id {id} out of range"
  else .error s!"object id {id} out of range"

partial def resolveVal (fuel : Nat) (j : Lean.Json) (rs : ResolveState)
    : ResM (Val × ResolveState) :=
  match fuel with
  | 0 => .error "value recursion depth exceeded"
  | fuel + 1 =>
      match Lean.Json.getArr? j with
      | .error e => .error s!"value is not an array: {e}"
      | .ok arr =>
          if arr.size < 2 then .error "value array too short"
          else
            match arr[0]!.getStr? with
            | .error e => .error s!"value tag not string: {e}"
            | .ok "i" =>
                match arr[1]!.getStr? with
                | .error e => .error e
                | .ok s =>
                    match s.toInt? with
                    | some n => .ok (.int n, rs)
                    | none => .error s!"bad integer {s}"
            | .ok "f" =>
                match arr[1]!.getStr? with
                | .error e => .error e
                | .ok s =>
                    match parseFloatDecimal? s with
                    | some f => .ok (.float f.toBits, rs)
                    | none => .error s!"bad float {s}"
            | .ok "s" =>
                match arr[1]!.getStr? with
                | .error e => .error e
                | .ok name =>
                    let (v, st') := rs.st.ensureSymbol name
                    .ok (v, { rs with st := st' })
            | .ok "r" =>
                match arr[1]!.getNat? with
                | .error e => .error e
                | .ok id => resolveObj fuel id rs
            | .ok tag => .error s!"unknown value tag {tag}"

partial def resolveVals (fuel : Nat) (js : Array Lean.Json) (rs : ResolveState)
    : ResM (Array Val × ResolveState) :=
  match fuel with
  | 0 => .error "list resolution depth exceeded"
  | fuel + 1 =>
      let rec go (i : Nat) (acc : Array Val) (rs : ResolveState) : ResM (Array Val × ResolveState) :=
        if i < js.size then
          match resolveVal fuel js[i]! rs with
          | .error e => .error e
          | .ok (v, rs') => go (i + 1) (acc.push v) rs'
        else .ok (acc, rs)
      go 0 #[] rs

partial def resolveDesc (fuel : Nat) (id : Nat) (j : Lean.Json) (rs : ResolveState)
    : ResM (Val × ResolveState) :=
  match Lean.Json.getArr? j with
  | .error e => .error s!"object {id} is not an array: {e}"
  | .ok arr =>
      if arr.size < 2 then .error s!"object {id} descriptor too short"
      else
        match arr[0]!.getStr? with
        | .error e => .error e
        | .ok "cons" =>
            match resolveVal fuel arr[1]! rs with
            | .error e => .error e
            | .ok (a, rs1) =>
                match resolveVal fuel arr[2]! rs1 with
                | .error e => .error e
                | .ok (d, rs2) =>
                    let (p, h') := rs2.st.heap.alloc (.cons a d)
                    let v := Val.ref p
                    let resolved := rs2.resolved.set! id (some v)
                    .ok (v, { rs2 with st := { rs2.st with heap := h' }, resolved := resolved })
        | .ok "str" =>
            match arr[1]!.getStr?, arr[2]! with
            | .ok hex, .bool mb =>
                match parseHexBytes hex with
                | .error e => .error e
                | .ok bytes =>
                    let (p, h') := rs.st.heap.alloc (.str bytes mb)
                    let v := Val.ref p
                    let resolved := rs.resolved.set! id (some v)
                    .ok (v, { rs with st := { rs.st with heap := h' }, resolved := resolved })
            | _, _ => .error s!"bad string object {id}"
        | .ok "vec" =>
            match arr[1]!.getArr? with
            | .error e => .error e
            | .ok elems =>
                match resolveVals fuel elems rs with
                | .error e => .error e
                | .ok (vs, rs') =>
                    let (p, h') := rs'.st.heap.alloc (.vec vs)
                    let v := Val.ref p
                    let resolved := rs'.resolved.set! id (some v)
                    .ok (v, { rs' with st := { rs'.st with heap := h' }, resolved := resolved })
        | .ok "record" =>
            match arr[1]!.getArr? with
            | .error e => .error e
            | .ok elems =>
                match resolveVals fuel elems rs with
                | .error e => .error e
                | .ok (vs, rs') =>
                    let (p, h') := rs'.st.heap.alloc (.record vs)
                    let v := Val.ref p
                    let resolved := rs'.resolved.set! id (some v)
                    .ok (v, { rs' with st := { rs'.st with heap := h' }, resolved := resolved })
        | .ok "hash" =>
            match arr[1]!.getStr?, arr[2]!.getArr? with
            | .ok testName, .ok entries =>
                let test? := match testName with
                  | "eq" => some HashTest.eq
                  | "eql" => some HashTest.eql
                  | "equal" => some HashTest.equal
                  | _ => none
                match test? with
                | none => .error s!"unknown hash test {testName}"
                | some test =>
                    let rec resolveEntries (i : Nat) (acc : List (Val × Val))
                        (rs : ResolveState) : ResM (List (Val × Val) × ResolveState) :=
                      if i < entries.size then
                        match entries[i]!.getArr? with
                        | .error e => .error e
                        | .ok pair =>
                            if pair.size < 2 then .error "hash pair too short"
                            else
                              match resolveVal fuel pair[0]! rs with
                              | .error e => .error e
                              | .ok (k, rs1) =>
                                  match resolveVal fuel pair[1]! rs1 with
                                  | .error e => .error e
                                  | .ok (v, rs2) => resolveEntries (i+1) ((k,v)::acc) rs2
                      else .ok (acc.reverse, rs)
                    match resolveEntries 0 [] rs with
                    | .error e => .error e
                    | .ok (es, rs') =>
                        let (p, h') := rs'.st.heap.alloc (.hash test es)
                        let v := Val.ref p
                        let resolved := rs'.resolved.set! id (some v)
                        .ok (v, { rs' with st := { rs'.st with heap := h' }, resolved := resolved })
            | _, _ => .error s!"bad hash object {id}"
        | .ok "bcfn" =>
            if arr.size < 5 then .error "bcfn descriptor too short"
            else
              match arr[1]!.getNat?, arr[2]!.getStr?, arr[3]!.getArr?, arr[4]!.getNat? with
              | .ok argsBits, .ok hex, .ok constJs, .ok maxdepth =>
                  match parseHexBytes hex with
                  | .error e => .error e
                  | .ok bytes =>
                      match resolveVals fuel constJs rs with
                      | .error e => .error e
                      | .ok (consts, rs') =>
                          let code : Code :=
                            { args := ArgDesc.ofBits argsBits
                            , bytes := bytes
                            , consts := consts
                            , maxdepth := maxdepth }
                          let (p, h') := rs'.st.heap.alloc (.bcfn code)
                          let v := Val.ref p
                          let resolved := rs'.resolved.set! id (some v)
                          .ok (v, { rs' with st := { rs'.st with heap := h' }, resolved := resolved })
              | _, _, _, _ => .error s!"bad bcfn object {id}"
        | .ok "opaque" =>
            match arr[1]!.getStr? with
            | .error e => .error e
            | .ok tag =>
                let (p, h') := rs.st.heap.alloc (.opaqueVal tag)
                let v := Val.ref p
                let resolved := rs.resolved.set! id (some v)
                .ok (v, { rs with st := { rs.st with heap := h' }, resolved := resolved })
        | .ok kind => .error s!"unknown object kind {kind}"

end

/-- Load an `.elcj` document from a string. -/
def loadElcjString (text : String) (σ : State := {}) : Except String LoadedFile := do
  let root ← match Lean.Json.parse text with
    | .ok j => pure j
    | .error e => throw s!"JSON parse error: {e}"
  let fmt ← getField root "format" >>= asStr
  if fmt != "lean-elc" then throw s!"unexpected format {fmt}"
  let ver ← getField root "version" >>= asNat
  if ver != 1 then throw s!"unsupported version {ver}"
  let emacsVersion ← getField root "emacs_version" >>= asStr
  let objsJson ← getField root "objects" >>= asArr
  let funcsJson ← getField root "functions" >>= asArr
  let initialRS : ResolveState :=
    { st := σ, objs := objsJson
    , resolved := Array.replicate objsJson.size none }
  let fuel := objsJson.size + 16
  -- resolve functions sequentially, threading resolve state
  let rec loadFuncs (i : Nat) (rs : ResolveState) (acc : Array LoadedFunc)
      : ResM (Array LoadedFunc × ResolveState) :=
    if i < funcsJson.size then
      let fj := funcsJson[i]!
      match Lean.Json.getObjVal? fj "name", Lean.Json.getObjVal? fj "args", Lean.Json.getObjVal? fj "bytes",
            Lean.Json.getObjVal? fj "consts", Lean.Json.getObjVal? fj "maxdepth" with
      | .ok nameJ, .ok argsJ, .ok bytesJ, .ok constsJ, .ok depthJ =>
          match Lean.Json.getStr? nameJ, Lean.Json.getNat? argsJ, Lean.Json.getStr? bytesJ,
                Lean.Json.getArr? constsJ, Lean.Json.getNat? depthJ with
          | .ok name, .ok argsBits, .ok bytesHex, .ok constsArr, .ok maxdepth =>
              match parseHexBytes bytesHex with
              | .error e => .error e
              | .ok bytes =>
                  match resolveVals fuel constsArr rs with
                  | .error e => .error e
                  | .ok (consts, rs1) =>
                      let sourceHash? : Option String :=
                        match Lean.Json.getObjVal? fj "source_hash" with
                        | .ok (.str s) => some s
                        | _ => none
                      let code : Code :=
                        { args := ArgDesc.ofBits argsBits
                        , bytes := bytes
                        , consts := consts
                        , maxdepth := maxdepth }
                      let lf : LoadedFunc :=
                        { name := name, code := code, sourceHash := sourceHash? }
                      loadFuncs (i + 1) rs1 (acc.push lf)
          | _, _, _, _, _ => .error s!"bad function record at index {i}"
      | _, _, _, _, _ => .error s!"missing function field at index {i}"
    else .ok (acc, rs)
  match loadFuncs 0 initialRS #[] with
  | .error e => .error e
  | .ok (funcs, rs) =>
      -- install each loaded function in its symbol's function cell
      let rec install (i : Nat) (funcs : Array LoadedFunc) (st : State)
          : State :=
        if i < funcs.size then
          match funcs[i]? with
          | none => st
          | some f =>
              let (p, h') := st.heap.alloc (.bcfn f.code)
              let (sid, syms') := st.syms.intern f.name
              let st1 := { st with heap := h', syms := syms'.setFunctionCell sid (some (.ref p)) }
              install (i + 1) funcs st1
        else st
      let stFinal := install 0 funcs rs.st
      pure { emacsVersion := emacsVersion, functions := funcs, state := stFinal }

/-! ## Serialization back to `.elcj` for round-trip validation -/

namespace Write

def hexDigits : Array Char :=
  "0123456789abcdef".toList.toArray

def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigits[n / 16]!, hexDigits[n % 16]!]

def bytesHex (bs : ByteArray) : String :=
  String.join (bs.toList.map hexByte)

def jsonStr (s : String) : String :=
  let esc := s.toList.map fun c =>
    if c == '"' then "\\\""
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c == '\r' then "\\r"
    else if c == '\t' then "\\t"
    else if c.toNat < 32 then
      let n := c.toNat
      s!"\\u{n / 4096 % 16}{(n / 256) % 16}{(n / 16) % 16}{n % 16}"
    else String.ofList [c]
  "\"" ++ String.join esc ++ "\""

structure SerState where
  heap   : Heap
  syms   : SymTable
  ids    : Array (Option Nat)
  descs  : Array (Option String)
  nextId : Nat

def initSer (st : State) : SerState :=
  { heap := st.heap, syms := st.syms
  , ids := Array.replicate st.heap.size none
  , descs := #[], nextId := 0 }

/-- Assign (or return) the object id for heap pointer `p`. -/
def assignId (p : Ptr) (s : SerState) : Nat × SerState :=
  match s.ids[p]? with
  | some (some id) => (id, s)
  | _ =>
      let id := s.nextId
      let ids := s.ids.set! p (some id)
      let descs := if id == s.descs.size then s.descs.push none
                   else s.descs.set! id none
      (id, { s with ids := ids, descs := descs, nextId := id + 1 })

/-- Does heap pointer `p` already have an id assigned? -/
def idOf? (p : Ptr) (s : SerState) : Option Nat :=
  match s.ids[p]? with
  | some (some id) => some id
  | _ => none

mutual
partial def encVal (fuel : Nat) (v : Val) (s : SerState) : String × SerState :=
  match fuel with
  | 0 => ("[\"i\",\"0\"]", s)
  | fuel + 1 =>
      match v with
      | .int n => (s!"[\"i\",\"{n}\"]", s)
      | .float bits =>
          let f := Float.ofBits bits
          (s!"[\"f\",{jsonStr f.toString}]", s)
      | .sym id =>
          let name := (s.syms.name? id).getD ""
          (s!"[\"s\",{jsonStr name}]", s)
      | .ref p =>
          match idOf? p s with
          | some id => (s!"[\"r\",{id}]", s)
          | none =>
              let (id, s1) := assignId p s
              let (desc, s2) := encObj fuel p s1
              let descs := if id < s2.descs.size then s2.descs.set! id (some desc)
                           else s2.descs.push (some desc)
              (s!"[\"r\",{id}]", { s2 with descs := descs })

partial def encObj (fuel : Nat) (p : Ptr) (s : SerState) : String × SerState :=
  match s.heap[p]? with
  | none => ("[\"opaque\",\"missing\"]", s)
  | some obj =>
      match obj with
      | .cons car cdr =>
          let (a, s1) := encVal fuel car s
          let (d, s2) := encVal fuel cdr s1
          (s!"[\"cons\",{a},{d}]", s2)
      | .str bytes mb =>
          (s!"[\"str\",\"{bytesHex bytes}\",{if mb then "true" else "false"}]", s)
      | .vec elems =>
          let (arr, s1) := encVals fuel elems s
          (s!"[\"vec\",[{arr}]]", s1)
      | .record elems =>
          let (arr, s1) := encVals fuel elems s
          (s!"[\"record\",[{arr}]]", s1)
      | .hash test entries =>
          let testName := match test with
            | .eq => "eq" | .eql => "eql" | .equal => "equal"
          let rec go (es : List (Val × Val)) (acc : List String) (s : SerState)
              : List String × SerState :=
            match es with
            | [] => (acc.reverse, s)
            | (k, v) :: rest =>
                let (kj, s1) := encVal fuel k s
                let (vj, s2) := encVal fuel v s1
                go rest (s!"[{kj},{vj}]" :: acc) s2
          let (es, s1) := go entries [] s
          (s!"[\"hash\",{jsonStr testName},[{String.intercalate "," es}]]", s1)
      | .bcfn code =>
          let (fj, s1) := encCode fuel code s
          (s!"[\"bcfn\",{fj}]", s1)
      | .closure code captured =>
          let tail := code.consts.toList.drop captured.size
          let eff : Code := { code with consts := (captured.toList ++ tail).toArray }
          let (fj, s1) := encCode fuel eff s
          (s!"[\"bcfn\",{fj}]", s1)
      | .opaqueVal tag => (s!"[\"opaque\",{jsonStr tag}]", s)

partial def encCode (fuel : Nat) (code : Code) (s : SerState) : String × SerState :=
  let (consts, s1) := encVals fuel code.consts s
  (s!"{ArgDesc.toBits code.args},\"{bytesHex code.bytes}\",[{consts}],{code.maxdepth}", s1)

partial def encVals (fuel : Nat) (vs : Array Val) (s : SerState) : String × SerState :=
  let rec go (i : Nat) (acc : List String) (s : SerState) : List String × SerState :=
    if i < vs.size then
      let (vj, s1) := encVal fuel vs[i]! s
      go (i + 1) (vj :: acc) s1
    else (acc.reverse, s)
  let (xs, s1) := go 0 [] s
  (String.intercalate "," xs, s1)
end

end Write

/-- Serialize a loaded file back to canonical `.elcj`. -/
def writeElcj (lf : LoadedFile) : String :=
  let s0 := Write.initSer lf.state
  let step (st : Write.SerState × List String) (f : LoadedFunc) : Write.SerState × List String :=
    let (s, acc) := st
    let (consts, s1) := Write.encVals 1000000 f.code.consts s
    let h := match f.sourceHash with
      | some sh => Write.jsonStr sh
      | none => "null"
    let fj := "{\"name\":" ++ Write.jsonStr f.name
      ++ ",\"args\":" ++ toString (ArgDesc.toBits f.code.args)
      ++ ",\"bytes\":\"" ++ Write.bytesHex f.code.bytes
      ++ "\",\"consts\":[" ++ consts ++ "],\"maxdepth\":" ++ toString f.code.maxdepth
      ++ ",\"source_hash\":" ++ h ++ "}"
    (s1, fj :: acc)
  let (s1, revJsons) := lf.functions.foldl step (s0, [])
  let fnJsons := revJsons.reverse
  let objJsons : List String :=
    (List.range s1.descs.size).map fun i =>
      match s1.descs[i]? with
      | some (some d) => d
      | _ => "[\"opaque\",\"missing\"]"
  "{\"format\":\"lean-elc\",\"version\":1,\"emacs_version\":" ++ Write.jsonStr lf.emacsVersion
    ++ ",\"objects\":[" ++ String.intercalate "," objJsons ++ "]"
    ++ ",\"functions\":[" ++ String.intercalate "," fnJsons ++ "]}\n"

end Loader

end LeanElc
