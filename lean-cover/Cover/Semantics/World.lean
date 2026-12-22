import Cover.Semantics.Lemmas

/-
# State

What a function that reads or changes state does.  The world has the variables
and the buffers; all else, such as the text and the windows, is one number that
nobody looks into.

What the model does not know is in `Emacs`: a function that says what every
unknown call does.  A theorem is for all of them, so it holds whatever Emacs,
a package or a hook does there.  There is no axiom about them, and so none that
could be false.  Only `Emacs.run` limits what an unknown call can do, and each
limit is a fact about Emacs:

* a buffer that was killed stays dead, and a new one is a new object;
* the current buffer is alive;
* a variable that has a default value keeps one (nothing calls `makunbound`);
* what the caller bound with `let` is still bound;
* it comes back.  An unknown function that never ends is not our fault, and the
  ledger keeps the call as an open entry.

Lists and strings do not change here.  That is what the rule `owned` is for: a
change of a list is an entry where it is made, and the generator refuses it.
-/

namespace Cover

/-- What has to be put back when a binding ends. -/
inductive Undo where
  | buffer (b : Nat)
  /-- `save-excursion`; the place in the text is not in the model. -/
  | excursion (b : Nat)
  | restriction
  /-- `b` is the buffer where the `let` was. -/
  | default (name : String) (b : Nat) (old : Option Val)
  | «local» (name : String) (b : Nat) (old : Val)
  /-- `unwind-protect`: a function to call. -/
  | protect (f : Val)

structure World where
  /-- The default values. -/
  vars : String → Option Val
  /-- The buffer-local values. -/
  locals : Nat → String → Option Val
  /-- The variables that become local when they are set. -/
  auto : String → Bool
  live : List Nat
  /-- Buffers from this one on do not exist yet. -/
  next : Nat
  current : Nat
  undo : List Undo
  /-- All that the model does not look into. -/
  other : Nat

namespace World

/-- What is always true of Emacs. -/
def Ok (w : World) : Prop := w.current ∈ w.live ∧ ∀ b ∈ w.live, b < w.next

instance (w : World) : Decidable w.Ok := by unfold Ok; exact inferInstance

/-- The value of a variable in the current buffer. -/
def value (w : World) (name : String) : Option Val :=
  (w.locals w.current name).orElse fun _ => w.vars name

/-- `w'` can come after `w`: the dead stay dead, and the new are new. -/
def Leads (w w' : World) : Prop :=
  w.next ≤ w'.next ∧ (∀ b ∈ w'.live, b ∈ w.live ∨ w.next ≤ b) ∧
  ∀ name, w.vars name ≠ none → w'.vars name ≠ none

theorem Leads.refl (w : World) : Leads w w :=
  ⟨Nat.le_refl _, fun _ h => .inl h, fun _ h => h⟩

theorem Leads.trans {u v w : World} (h : Leads u v) (h' : Leads v w) :
    Leads u w := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  refine ⟨Nat.le_trans a a', fun x hx => ?_, fun n hn => c' n (c n hn)⟩
  rcases b' x hx with hx | hx
  · exact b x hx
  · exact .inr (Nat.le_trans a hx)

end World

/-- A computation with state.  A change made before a signal stays. -/
abbrev Act := ExceptT Signal (StateT World Option)

/-- Code without state, among code with it. -/
instance : MonadLift Res Act where
  monadLift r := fun w =>
    match r.run with
    | none => none
    | some x => some (x, w)

/-- Unknown calls: the value or the data of a signal, and what comes after. -/
structure Emacs where
  call : String → List Val → World → Except Val Val × World
  /-- What the parts outside the model are after a place is put back. -/
  settle : World → Nat
  /-- Whether an error is one of these conditions, or a `throw` has this tag,
  when the model cannot tell.  It gets the data of the signal. -/
  catches : Val → List String → Bool

namespace Emacs

/-- An outcome that the model has no reason to doubt, or no change at all. -/
def after (w w' : World) : World :=
  if w.next ≤ w'.next ∧ (∀ b ∈ w'.live, b ∈ w.live ∨ w.next ≤ b) ∧ w'.Ok then
    { w' with
      undo := w.undo
      vars := fun n => (w'.vars n).orElse fun _ => w.vars n }
  else w

def outcome (f : String) : Except Val Val → Except Signal Val
  | .ok v => .ok v
  | .error d => .error (.foreign f d)

/-- Call a function that may do anything. -/
def run (E : Emacs) (f : String) (args : List Val) : Act Val := fun w =>
  let r := E.call f args w
  some (outcome f r.1, after w r.2)

/-- Call a function that changes no variable and no buffer list.  What it
returns is unknown, and so is the rest of the world after it. -/
def ask (E : Emacs) (f : String) (args : List Val) : Act Val := fun w =>
  let r := E.call f args w
  some (outcome f r.1, { w with other := r.2.other })

end Emacs

namespace State

/-- Change the world and return `v`. -/
def change (f : World → World) (v : Val) : Act Val := fun w => some (.ok v, f w)

/-- `symbol-value` of a literal name. -/
def get (name : String) : Act Val := fun w =>
  match w.value name with
  | some v => some (.ok v, w)
  | none => some (.error (.void name), w)

/-- `boundp` of a literal name. -/
def boundp (name : String) : Act Val := fun w =>
  some (.ok (ofBool (w.value name).isSome), w)

def putLocal (name : String) (b : Nat) (v : Val) (w : World) : World :=
  { w with locals := fun b' n =>
      if b' = b ∧ n = name then some v else w.locals b' n }

def putDefault (name : String) (v : Option Val) (w : World) : World :=
  { w with vars := fun n => if n = name then v else w.vars n }

/-- Whether a `let` in this buffer has the default value of the variable. -/
def lent (name : String) (w : World) : Bool :=
  w.undo.any fun
    | .default n b _ => n = name ∧ b = w.current
    | _ => false

/-- `setq` of a variable that is not lexical.  One that becomes local when it
is set does not while a `let` has its default value. -/
def set (name : String) (v : Val) : Act Val :=
  change (fun w =>
    if (w.locals w.current name).isSome ∨ (w.auto name ∧ ¬ lent name w) then
      putLocal name w.current v w
    else putDefault name (some v) w) v

def push (u : World → Undo) : Act Val :=
  change (fun w => { w with undo := u w :: w.undo }) .nil

/-- `let` of a variable that is not lexical. -/
def bind (name : String) (v : Val) : Act Val :=
  change (fun w =>
    match w.locals w.current name with
    | some old =>
        putLocal name w.current v
          { w with undo := .«local» name w.current old :: w.undo }
    | none =>
        putDefault name (some v)
          { w with undo := .default name w.current (w.vars name) :: w.undo }) .nil

def saveBuffer : Act Val := push fun w => .buffer w.current
def saveExcursion : Act Val := push fun w => .excursion w.current
def saveRestriction : Act Val := push fun _ => .restriction
def protect (f : Val) : Act Val := push fun _ => .protect f

/-- Go back to a buffer, unless it was killed meanwhile. -/
def goBack (b : Nat) (w : World) : World :=
  if b ∈ w.live then { w with current := b } else w

def undoOne (E : Emacs) : Undo → Act Val
  | .buffer b => change (goBack b) .nil
  | .excursion b =>
      change (fun w => let w := goBack b w; { w with other := E.settle w }) .nil
  | .restriction => change (fun w => { w with other := E.settle w }) .nil
  | .default n _ old => change (putDefault n old) .nil
  | .«local» n b old =>
      change (fun w => if b ∈ w.live ∧ (w.locals b n).isSome
        then putLocal n b old w else w) .nil
  | .protect f => E.run "funcall" [f]

/-- End the last `n` bindings. -/
def unbind (E : Emacs) : Nat → Act Val
  | 0 => pure .nil
  | n + 1 => fun w =>
      match w.undo with
      | [] => some (.error .outside, w)
      | u :: us =>
          (do let _ ← undoOne E u; unbind E n : Act Val) { w with undo := us }

def currentBuffer : Act Val := fun w => some (.ok (.object .buffer w.current), w)

def bufferLive (v : Val) : Act Val := fun w =>
  match v with
  | .object .buffer b => some (.ok (ofBool (decide (b ∈ w.live))), w)
  | _ => some (.ok .nil, w)

/-- `set-buffer`.  Which buffer has a name only Emacs knows; when none has it,
that is an error like any other. -/
def setBuffer (E : Emacs) (v : Val) : Act Val := fun w =>
  match v with
  | .object .buffer b =>
      if b ∈ w.live then some (.ok v, { w with current := b })
      else some (.error .deletedBuffer, w)
  | .str _ | .object .rawString _ =>
      match (E.call "get-buffer" [v] w).1 with
      | .ok (.object .buffer b) =>
          if b ∈ w.live then
            some (.ok (.object .buffer b), { w with current := b })
          else some (.error (.raised "error" (ofList [.str "No buffer named"])), w)
      | _ => some (.error (.raised "error" (ofList [.str "No buffer named"])), w)
  | v => some (.error (.wrongType "stringp" v), w)

/-- `aref`, of an array the model does not look into as well. -/
def aref (E : Emacs) (v index : Val) : Act Val :=
  if Prim.isArray v then E.ask "aref" [v, index] else Prim.aref v index

/-- `aset`, only of an array the model does not look into. -/
def aset (E : Emacs) (v index x : Val) : Act Val :=
  if Prim.isArray v then E.ask "aset" [v, index, x]
  else match v with
    | .str _ => throw .outside
    | v => liftM (wrong "arrayp" v : Res Val)

/-! ### Errors -/

/-- Errors of Emacs itself whose parent is `error`. -/
def ordinary : List String := ["error", "user-error", "wrong-type-argument",
  "args-out-of-range", "arith-error", "void-variable", "void-function",
  "wrong-number-of-arguments", "file-missing", "file-error", "search-failed"]

/-- What a handler of `conditions` gets of an error, or `none` if the error
goes on.  `outside` always goes on: what the model does not know must not get
lost in a handler. -/
def conditions (E : Emacs) (names : List String) (e : Signal) : Option Val :=
  let known (name : String) (data : Val) : Option Val :=
    if name ∈ names ∨ "t" ∈ names ∨
        ("error" ∈ names ∧ name ∈ ordinary) then
      some (.cons (.sym name) data)
    else none
  match e with
  | .wrongType p v => known "wrong-type-argument" (ofList [.sym p, v])
  | .arith => known "arith-error" .nil
  | .outOfRange data => known "args-out-of-range" data
  | .void name => known "void-variable" (ofList [.sym name])
  | .deletedBuffer => known "error" (ofList [.str "Selecting deleted buffer"])
  | .raised name data =>
      match known name data with
      | some v => some v
      | none =>
          -- A condition that a package defined may have any parent.
          if name ∉ ordinary ∧ E.catches (.cons (.sym name) data) names then
            some (.cons (.sym name) data)
          else none
  | .foreign _ data => if E.catches data names then some data else none
  | .thrown _ _ | .outside => none

/-- What `catch` returns when something is thrown to `tag`. -/
def tag (E : Emacs) (tag : Val) (e : Signal) : Option Val :=
  match e with
  | .thrown t v => if t = tag ∧ Prim.hasIdentity tag then some v else none
  | .foreign _ data => if E.catches data ["catch"] then some data else none
  | _ => none

/-- Run `body`.  A signal that `catches` takes ends the bindings that were made
since, and is the result. -/
def handle {α : Type} (E : Emacs) (catches : Signal → Option Val)
    (body : Act α) : Act (Except Val α) := fun w =>
  match body w with
  | none => none
  | some (.ok a, w') => some (.ok (.ok a), w')
  | some (.error e, w') =>
      match catches e with
      | none => some (.error e, w')
      | some v =>
          (do let _ ← unbind E (w'.undo.length - w.undo.length)
              pure (.error v) : Act (Except Val α)) w'

/-- `signal`. -/
def signal (name data : Val) : Act Val :=
  match name with
  | .sym s => if s = "nil" then throw .outside else throw (.raised s data)
  | _ => throw .outside

/-- `error` and `user-error`; the message is not in the model. -/
def raise (E : Emacs) (name : String) (args : List Val) : Act Val := do
  let message ← E.ask "format-message" args
  throw (.raised name (ofList [message]))

/-- `throw`. -/
def throwTo (t v : Val) : Act Val :=
  if Prim.hasIdentity t then throw (.thrown t v) else throw .outside

end State

/-! ## Claims -/

/-- The signals that are not the fault of the code: those of unknown calls. -/
def allowed : Signal → World → Prop := fun e _ => ∃ f d, e = .foreign f d

/-- The code ends, and what it returns and leaves behind satisfies `post`.  What
it signals satisfies `err`: nothing by itself; only a call to unknown code may
signal. -/
def Ends {α : Type} (m : Act α) (w : World) (post : α → World → Prop)
    (err : Signal → World → Prop := allowed) : Prop :=
  (∃ v w', m w = some (.ok v, w') ∧ post v w') ∨
  ∃ e w', m w = some (.error e, w') ∧ err e w'

theorem allowed_foreign (f : String) (d : Val) (w : World) :
    allowed (.foreign f d) w := ⟨f, d, rfl⟩

namespace Ends

variable {α β : Type} {w : World} {err : Signal → World → Prop}

theorem of_ok {m : Act α} {v : α} {w' : World} (h : m w = some (.ok v, w'))
    (post : α → World → Prop) : Ends m w post err ↔ post v w' := by
  constructor
  · rintro (⟨v', w'', h', hp⟩ | ⟨e, w'', h', _⟩)
    · rw [h] at h'; cases h'; exact hp
    · rw [h] at h'; cases h'
  · exact fun hp => .inl ⟨v, w', h, hp⟩

theorem of_error {m : Act α} {e : Signal} {w' : World}
    (h : m w = some (.error e, w')) (post : α → World → Prop) :
    Ends m w post err ↔ err e w' := by
  constructor
  · rintro (⟨v', w'', h', _⟩ | ⟨e', w'', h', he⟩)
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'; exact he
  · exact fun he => .inr ⟨e, w', h, he⟩

@[elisp] theorem pure_iff (v : α) (post : α → World → Prop) :
    Ends (pure v) w post err ↔ post v w := of_ok rfl post

theorem throw_iff (e : Signal) (post : α → World → Prop) :
    Ends (throw e : Act α) w post err ↔ err e w := of_error rfl post

theorem mono {m : Act α} {p q : α → World → Prop} (h : Ends m w p err)
    (hpq : ∀ v w', p v w' → q v w') : Ends m w q err := by
  rcases h with ⟨v, w', h, hp⟩ | h
  · exact .inl ⟨v, w', h, hpq v w' hp⟩
  · exact .inr h

@[elisp] theorem bind_iff (m : Act α) (f : α → Act β)
    (post : β → World → Prop) :
    Ends (m >>= f) w post err ↔
      Ends m w (fun a w' => Ends (f a) w' post err) err := by
  have key : (m >>= f) w = (match m w with
      | none => none
      | some (.ok a, w') => f a w'
      | some (.error e, w') => some (.error e, w')) := by
    show (ExceptT.bind m f) w = _
    simp only [ExceptT.bind, ExceptT.mk, Bind.bind, StateT.bind, Option.bind]
    cases h : m w with
    | none => rfl
    | some r =>
        obtain ⟨r, w'⟩ := r
        cases r <;> rfl
  cases h : m w with
  | none =>
      rw [h] at key
      simp only [Ends, key, h]
      simp
  | some r =>
      obtain ⟨r, w'⟩ := r
      rw [h] at key
      cases r with
      | ok a =>
          rw [of_ok h]
          simp only [Ends, key]
      | error e => rw [of_error h, of_error key]

@[elisp] theorem ite_iff (c : Prop) [Decidable c] (x y : Act α)
    (post : α → World → Prop) :
    Ends (if c then x else y) w post err ↔
      (c → Ends x w post err) ∧ (¬ c → Ends y w post err) := by
  split <;> simp [*]

/-- Code without state: it returns, and the world is the same. -/
theorem lift {r : Res α} {v : α} (h : r = pure v)
    {post : α → World → Prop} (hp : post v w) :
    Ends (liftM r : Act α) w post err := by
  subst h
  exact .inl ⟨v, w, rfl, hp⟩

@[elisp] theorem lift_pure (v : α) (post : α → World → Prop) :
    Ends (liftM (pure v : Res α) : Act α) w post err ↔ post v w :=
  pure_iff v post

theorem lift_throw (e : Signal) (post : α → World → Prop) :
    Ends (liftM (throw e : Res α) : Act α) w post err ↔ err e w :=
  of_error rfl post

@[elisp] theorem lift_ite (c : Prop) [Decidable c] (x y : Res α)
    (post : α → World → Prop) :
    Ends (liftM (if c then x else y) : Act α) w post err ↔
      (c → Ends (liftM x : Act α) w post err) ∧
      (¬ c → Ends (liftM y : Act α) w post err) := by
  split <;> simp [*]

@[elisp] theorem change_iff (f : World → World) (v : Val)
    (post : Val → World → Prop) :
    Ends (State.change f v) w post err ↔ post v (f w) := of_ok rfl post

@[elisp] theorem currentBuffer_iff (post : Val → World → Prop) :
    Ends State.currentBuffer w post err ↔
      post (.object .buffer w.current) w :=
  of_ok rfl post

theorem visit {E : Emacs} {b : Nat} (hb : b ∈ w.live)
    {post : Val → World → Prop}
    (h : post (.object .buffer b) { w with current := b }) :
    Ends (State.setBuffer E (.object .buffer b)) w post err :=
  (of_ok (v := .object .buffer b) (w' := { w with current := b })
    (by simp [State.setBuffer, hb]) _).mpr h

/-- `set-buffer` of something that nobody checked: it goes to a buffer that is
alive, or it is an error. -/
theorem setBuffer {E : Emacs} {v : Val} {post : Val → World → Prop}
    (h : ∀ b, b ∈ w.live → post (.object .buffer b) { w with current := b })
    (dead : err .deletedBuffer w)
    (unnamed : err (.raised "error" (ofList [.str "No buffer named"])) w)
    (wrong : err (.wrongType "stringp" v) w) :
    Ends (State.setBuffer E v) w post err := by
  unfold Ends State.setBuffer
  split
  · rename_i b
    split
    · exact .inl ⟨_, _, rfl, h b ‹_›⟩
    · exact .inr ⟨_, _, rfl, dead⟩
  · split
    · rename_i b _
      split
      · exact .inl ⟨_, _, rfl, h b ‹_›⟩
      · exact .inr ⟨_, _, rfl, unnamed⟩
    · exact .inr ⟨_, _, rfl, unnamed⟩
  · split
    · rename_i b _
      split
      · exact .inl ⟨_, _, rfl, h b ‹_›⟩
      · exact .inr ⟨_, _, rfl, unnamed⟩
    · exact .inr ⟨_, _, rfl, unnamed⟩
  · exact .inr ⟨_, _, rfl, wrong⟩

/-- A variable that was read before in the same state has the same value. -/
theorem getAgain {name : String} {v : Val} (hv : w.value name = some v)
    {post : Val → World → Prop} (h : post v w) :
    Ends (State.get name) w post err :=
  (of_ok (v := v) (w' := w) (by simp [State.get, hv]) _).mpr h

/-- A variable with a default value can be read; the value may be anything. -/
theorem getLoaded {name : String} (hn : w.vars name ≠ none)
    {post : Val → World → Prop}
    (h : ∀ v, w.value name = some v → post v w) :
    Ends (State.get name) w post err := by
  obtain ⟨v, hv⟩ : ∃ v, w.value name = some v := by
    unfold World.value
    cases w.locals w.current name with
    | some v => exact ⟨v, rfl⟩
    | none =>
        cases hd : w.vars name with
        | none => exact absurd hd hn
        | some v => exact ⟨v, rfl⟩
  exact getAgain hv (h v hv)

/-- `boundp` says yes of a variable that can be read. -/
theorem boundp {name : String} {post : Val → World → Prop}
    (yes : ∀ v, w.value name = some v → post .t w) (no : post .nil w) :
    Ends (State.boundp name) w post err := by
  rw [of_ok (v := ofBool (w.value name).isSome) (w' := w) rfl]
  cases h : w.value name with
  | none => exact no
  | some v => exact yes v h

/-- Setting a variable leaves the buffers alone, and no variable without a
value. -/
theorem set {name : String} {v : Val} {post : Val → World → Prop}
    (h : ∀ f g, (∀ n, w.vars n ≠ none → f n ≠ none) →
      World.value { w with vars := f, locals := g } name = some v →
      (∀ n, n ≠ name →
        World.value { w with vars := f, locals := g } n = w.value n) →
      post v { w with vars := f, locals := g }) :
    Ends (State.set name v) w post err := by
  unfold State.set
  rw [change_iff]
  split
  · exact h w.vars _ (fun _ h => h) (by simp [World.value])
      fun n hn => by simp [World.value, hn]
  · rename_i hl
    have hl : w.locals w.current name = none := by
      cases hc : w.locals w.current name <;> simp_all
    refine h _ w.locals (fun n hn => ?_) (by simp [World.value, hl]) fun n hn => ?_
    · by_cases hc : n = name <;> simp [hc, hn]
    · simp [World.value, hn]

/-- What `let` leaves to be undone. -/
def Binding (u : Undo) : Prop :=
  (∃ n b old, u = .«local» n b old) ∨ ∃ n b old, u = .default n b (some old)

/-- `let` of a variable that has a value. -/
theorem bindVar {name : String} {v : Val} (hn : w.vars name ≠ none)
    {post : Val → World → Prop}
    (h : ∀ f g u, Binding u → (∀ n, w.vars n ≠ none → f n ≠ none) →
      World.value { w with vars := f, locals := g } name = some v →
      post .nil { w with vars := f, locals := g, undo := u :: w.undo }) :
    Ends (State.bind name v) w post err := by
  unfold State.bind
  rw [change_iff]
  split
  · rename_i old hl
    exact h w.vars _ _ (.inl ⟨_, _, old, rfl⟩) (fun _ h => h)
      (by simp [World.value])
  · rename_i hl
    obtain ⟨old, ho⟩ := Option.ne_none_iff_exists'.mp hn
    rw [ho]
    refine h _ w.locals _ (.inr ⟨name, _, old, rfl⟩) (fun n hn => ?_)
      (by simp [World.value, hl])
    by_cases hc : n = name <;> simp [hc]
    simpa [hc] using hn

/-- The end of a `let`. -/
theorem undoBinding {E : Emacs} {u : Undo} (hu : Binding u)
    {post : Val → World → Prop}
    (h : ∀ f g, (∀ n, w.vars n ≠ none → f n ≠ none) →
      post .nil { w with vars := f, locals := g }) :
    Ends (State.undoOne E u) w post err := by
  rcases hu with ⟨n, b, old, rfl⟩ | ⟨n, b, old, rfl⟩
  · simp only [State.undoOne, change_iff]
    split
    · exact h w.vars _ fun _ h => h
    · exact h w.vars w.locals fun _ h => h
  · simp only [State.undoOne, change_iff]
    refine h _ w.locals fun m hm => ?_
    by_cases hc : m = n <;> simp [hc]
    simpa [hc] using hm

/-- Code without state that returns, whatever it is that it returns. -/
theorem total {r : Res Val} (hr : ∃ v, r = pure v)
    {post : Val → World → Prop} (h : ∀ v, r = pure v → post v w) :
    Ends (liftM r : Act Val) w post err := by
  obtain ⟨v, hv⟩ := hr
  exact lift hv (h v hv)

/-- After an unknown call only what no code can undo is known, whether it
returned or signalled. -/
theorem run {E : Emacs} {f : String} {args : List Val} (hw : w.Ok)
    {post : Val → World → Prop}
    (h : ∀ v (w' : World), w'.Ok → w.Leads w' →
      (∀ n, w.vars n ≠ none → w'.vars n ≠ none) →
      post v { w' with undo := w.undo })
    (he : ∀ d (w' : World), w'.Ok → w.Leads w' →
      (∀ n, w.vars n ≠ none → w'.vars n ≠ none) →
      err (.foreign f d) { w' with undo := w.undo }) :
    Ends (E.run f args) w post err := by
  have hafter : ∀ w', (Emacs.after w w').Ok ∧ w.Leads (Emacs.after w w') ∧
      { Emacs.after w w' with undo := w.undo } = Emacs.after w w' := by
    intro w'
    unfold Emacs.after
    split
    · rename_i hr
      refine ⟨hr.2.2, ⟨hr.1, hr.2.1, fun n hn => ?_⟩, rfl⟩
      cases h' : w'.vars n <;> simp [h', hn]
    · exact ⟨hw, World.Leads.refl w, rfl⟩
  obtain ⟨a, b, c⟩ := hafter (E.call f args w).2
  cases hr : (E.call f args w).1 with
  | ok v =>
      have := h v _ a b b.2.2
      rw [c] at this
      exact .inl ⟨v, _, by simp only [Emacs.run, hr, Emacs.outcome], this⟩
  | error d =>
      have := he d _ a b b.2.2
      rw [c] at this
      exact .inr ⟨_, _, by simp only [Emacs.run, hr, Emacs.outcome], this⟩

/-- After a question the world is the same, but for what is not modelled. -/
theorem ask {E : Emacs} {f : String} {args : List Val}
    {post : Val → World → Prop}
    (h : ∀ v n, post v { w with other := n })
    (he : ∀ d n, err (.foreign f d) { w with other := n }) :
    Ends (E.ask f args) w post err := by
  cases hr : (E.call f args w).1 with
  | ok v =>
      exact .inl ⟨v, { w with other := (E.call f args w).2.other },
        by simp only [Emacs.ask, hr, Emacs.outcome], h v _⟩
  | error d =>
      exact .inr ⟨_, { w with other := (E.call f args w).2.other },
        by simp only [Emacs.ask, hr, Emacs.outcome], he d _⟩

/-- A handler: what follows holds when the body returns, and when the error is
caught, and an error that is not caught is as good as one without a handler. -/
theorem handle {E : Emacs} {c : Signal → Option Val} {body : Act α}
    {post : Except Val α → World → Prop}
    (h : Ends body w (fun a w' => post (.ok a) w') fun e w' =>
      (∀ v, c e = some v →
        Ends (State.unbind E (w'.undo.length - w.undo.length)) w'
          (fun _ w'' => post (.error v) w'') err) ∧
      (c e = none → err e w')) :
    Ends (State.handle E c body) w post err := by
  rcases h with ⟨a, w', hm, hp⟩ | ⟨e, w', hm, hc, hn⟩
  · exact .inl ⟨_, w', by simp only [State.handle, hm], hp⟩
  · cases hv : c e with
    | none => exact .inr ⟨e, w', by simp only [State.handle, hm, hv], hn hv⟩
    | some v =>
        have := hc v hv
        have key : State.handle E c body w =
            (do let _ ← State.unbind E (w'.undo.length - w.undo.length)
                pure (.error v) : Act (Except Val α)) w' := by
          simp only [State.handle, hm, hv]
        have hb : Ends (do
            let _ ← State.unbind E (w'.undo.length - w.undo.length)
            pure (.error v) : Act (Except Val α)) w' post err := by
          rw [bind_iff]
          exact this.mono fun _ _ hp => (pure_iff _ _).mpr hp
        unfold Ends at hb ⊢
        rw [key]
        exact hb

/-- `signal`, `error` and `throw`. -/
theorem signal {s : String} {d : Val} (hs : s ≠ "nil")
    {post : Val → World → Prop} (h : err (.raised s d) w) :
    Ends (State.signal (.sym s) d) w post err := by
  unfold State.signal
  simp only [hs, if_false]
  exact (throw_iff _ _).mpr h

theorem raise {E : Emacs} {s : String} {args : List Val}
    {post : Val → World → Prop}
    (h : ∀ v n, err (.raised s (ofList [v])) { w with other := n })
    (he : ∀ d n, err (.foreign "format-message" d) { w with other := n }) :
    Ends (State.raise E s args) w post err := by
  unfold State.raise
  rw [bind_iff]
  exact ask (fun v n => (throw_iff _ _).mpr (h v n)) he

theorem throwTo {t v : Val} (ht : Prim.hasIdentity t = true)
    {post : Val → World → Prop} (h : err (.thrown t v) w) :
    Ends (State.throwTo t v) w post err := by
  unfold State.throwTo
  rw [if_pos ht]
  exact (throw_iff _ _).mpr h

/-- Unbind as many as were bound, once that number is known. -/
theorem count {E : Emacs} {n : Nat} (k : Nat) (hk : n = k)
    {post : Val → World → Prop}
    (h : Ends (State.unbind E k) w post err) :
    Ends (State.unbind E n) w post err := hk ▸ h

/-- `buffer-live-p` says yes only of a buffer that is alive. -/
theorem bufferLive {v : Val} {post : Val → World → Prop}
    (yes : ∀ b, b ∈ w.live → v = .object .buffer b → post .t w)
    (no : post .nil w) :
    Ends (State.bufferLive v) w post err := by
  unfold Ends State.bufferLive
  split
  · rename_i b
    by_cases hb : b ∈ w.live
    · exact .inl ⟨_, _, rfl, by simpa [hb, ofBool] using yes b hb rfl⟩
    · exact .inl ⟨_, _, rfl, by simpa [hb, ofBool] using no⟩
  · exact .inl ⟨_, _, rfl, no⟩

end Ends

attribute [elisp] State.saveBuffer State.saveExcursion
  State.saveRestriction State.protect State.push

theorem Ends.unbind {E : Emacs} {n : Nat} {w : World} {u : Undo}
    {us : List Undo} {err : Signal → World → Prop} (h : w.undo = u :: us) {post : Val → World → Prop}
    (hp : Ends (State.undoOne E u) { w with undo := us }
      (fun _ w' => Ends (State.unbind E n) w' post err) err) :
    Ends (State.unbind E (n + 1)) w post err := by
  rw [← Ends.bind_iff] at hp
  unfold Ends at hp ⊢
  simpa only [State.unbind, h] using hp

@[elisp] theorem unbind_zero (E : Emacs) : State.unbind E 0 = pure .nil := rfl

namespace World

@[elisp] theorem ok_other (w : World) (n : Nat) :
    Ok { w with other := n } ↔ w.Ok := Iff.rfl

@[elisp] theorem ok_undo (w : World) (us : List Undo) :
    Ok { w with undo := us } ↔ w.Ok := Iff.rfl

@[elisp] theorem ok_vars (w : World) (f : String → Option Val) :
    Ok { w with vars := f } ↔ w.Ok := Iff.rfl

@[elisp] theorem ok_locals (w : World) (f : Nat → String → Option Val) :
    Ok { w with locals := f } ↔ w.Ok := Iff.rfl

theorem Ok.visit {w : World} (h : w.Ok) {b : Nat} (hb : b ∈ w.live) :
    Ok { w with current := b } := ⟨hb, h.2⟩

/-- The same buffers and one of them current: that is all there is to it. -/
theorem Ok.same {w : World} (h : w.Ok) {b : Nat} (hb : b ∈ w.live)
    {f : String → Option Val} {g : Nat → String → Option Val}
    {a : String → Bool} {us : List Undo} {n : Nat} :
    Ok ⟨f, g, a, w.live, w.next, b, us, n⟩ := ⟨hb, h.2⟩

theorem Ok.still {w : World} (h : w.Ok)
    {f : String → Option Val} {g : Nat → String → Option Val}
    {a : String → Bool} {us : List Undo} {n : Nat} :
    Ok ⟨f, g, a, w.live, w.next, w.current, us, n⟩ := h.same h.1

theorem Ok.goBack {w : World} (h : w.Ok) (b : Nat) : (State.goBack b w).Ok := by
  unfold State.goBack
  split
  · exact h.visit ‹_›
  · exact h

/-- What was killed is still dead later. -/
theorem Leads.dead {w w' : World} (h : w.Leads w') {b : Nat} (hb : b < w.next)
    (hd : b ∉ w.live) : b ∉ w'.live := by
  intro hl
  rcases h.2.1 b hl with h' | h'
  · exact hd h'
  · omega

@[elisp] theorem value_other (w : World) (n : Nat) (name : String) :
    value { w with other := n } name = w.value name := rfl

@[elisp] theorem value_undo (w : World) (us : List Undo) (name : String) :
    value { w with undo := us } name = w.value name := rfl

end World

/-! ## Automation

`cover_state` goes through code that is not in a loop, one step at a time, and
splits where the code does.  What it leaves are the calls that could signal, or
the claim at the end.  Unfold the blocks of the function with `simp only`
first; the skeleton of a proof does that. -/

/-- A world with one buffer where every variable is nil, to show that a
contract can be satisfied. -/
def World.start : World where
  vars _ := some .nil
  locals _ _ := none
  auto _ := false
  live := [0]
  next := 1
  current := 0
  undo := []
  other := 0

theorem World.start_ok : World.start.Ok := by decide

/-! Primitives that return whatever they are given. -/

namespace Prim

/-- A list that ends in `nil`. -/
inductive Proper : Val → Prop where
  | nil : Proper .nil
  | cons (x : Val) {y : Val} : Proper y → Proper (.cons x y)

theorem carSafe_total (v : Val) : ∃ r, carSafe v = pure r := by
  cases v <;> exact ⟨_, rfl⟩

theorem cdrSafe_total (v : Val) : ∃ r, cdrSafe v = pure r := by
  cases v <;> exact ⟨_, rfl⟩

theorem consp_total (v : Val) : ∃ r, consp v = pure r := by
  cases v <;> exact ⟨_, rfl⟩

theorem stringp_total (v : Val) : ∃ r, stringp v = pure r := by
  unfold stringp; split <;> exact ⟨_, rfl⟩

theorem symbolp_total (v : Val) : ∃ r, symbolp v = pure r := by
  unfold symbolp; split <;> exact ⟨_, rfl⟩

theorem integerp_total (v : Val) : ∃ r, integerp v = pure r := by
  unfold integerp; split <;> exact ⟨_, rfl⟩

theorem listp_total (v : Val) : ∃ r, listp v = pure r := by
  unfold listp; split <;> exact ⟨_, rfl⟩

theorem equal_total (x y : Val) : ∃ r, equal x y = pure r := ⟨_, rfl⟩

/-- Whether something is a given symbol is always known. -/
theorem eq_sym_total (x : Val) (s : String) : ∃ r, eq x (.sym s) = pure r := by
  unfold eq
  by_cases h : x = .sym s
  · exact ⟨.t, by simp [h, hasIdentity]⟩
  · exact ⟨.nil, by simp [h]⟩

theorem member_total (x : Val) {v : Val} (h : Proper v) :
    ∃ r, member x v = pure r := by
  suffices h : ∀ whole, ∃ r, memberFrom whole x v = pure r from h v
  intro whole
  induction h with
  | nil => exact ⟨_, rfl⟩
  | cons y _ ih =>
      unfold memberFrom
      split
      · exact ⟨_, rfl⟩
      · exact ih

end Prim

/-- Show that a primitive returns. -/
macro "cover_total" : tactic =>
  `(tactic| first
    | exact Prim.carSafe_total _ | exact Prim.cdrSafe_total _
    | exact Prim.consp_total _ | exact Prim.stringp_total _
    | exact Prim.symbolp_total _ | exact Prim.integerp_total _
    | exact Prim.listp_total _ | exact Prim.equal_total _ _
    | exact Prim.eq_sym_total _ _
    | exact Prim.member_total _ (by repeat constructor))

/-- Show that a state is one that Emacs can be in. -/
macro "cover_ok" : tactic =>
  `(tactic| first
    | assumption
    | exact World.Ok.same (by assumption) (by assumption)
    | exact World.Ok.still (by assumption))

/-- Show how many bindings were made. -/
macro "cover_count" : tactic =>
  `(tactic| (simp only [List.length_cons]; omega))

/-- Show that a variable has a default value: it had one before. -/
macro "cover_loaded" : tactic =>
  `(tactic| first
    | assumption
    | solve_by_elim (maxDepth := 40))

/-- One step.  The lemmas are tried without unfolding anything, or each that
does not fit would cost as much as one that does. -/
macro "cover_step" : tactic =>
  `(tactic| first
    | with_reducible exact trivial
    | with_reducible exact allowed_foreign _ _ _
    | (with_reducible refine Ends.run ?_ ?_ ?_; (next => cover_ok))
    | (with_reducible refine Ends.ask ?_ ?_)
    | (with_reducible refine Ends.bufferLive ?_ ?_)
    | (with_reducible refine Ends.boundp ?_ ?_)
    | (with_reducible refine Ends.unbind (by rfl) ?_)
    | (with_reducible refine Ends.undoBinding (by assumption) ?_; intro _ _ _)
    | (with_reducible refine Ends.visit (by assumption) ?_)
    | (with_reducible refine Ends.setBuffer ?_ ?_ ?_ ?_)
    | (with_reducible refine Ends.set ?_; intro _ _ _ _ _)
    | (with_reducible refine Ends.bindVar ?_ ?_; (next => cover_loaded);
       intro _ _ _ _ _ _)
    | (with_reducible refine Ends.getAgain (by assumption) ?_)
    | (with_reducible refine Ends.getLoaded ?_ ?_; (next => cover_loaded);
       intro _ _)
    | (with_reducible refine Ends.total ?_ ?_; (next => cover_total); intro _ _)
    | (with_reducible refine Ends.handle ?_)
    | (with_reducible refine Ends.signal (by decide) ?_)
    | (with_reducible refine Ends.raise ?_ ?_)
    | (with_reducible refine Ends.throwTo (by decide) ?_)
    | (with_reducible refine Ends.count 0 (by cover_count) ?_)
    | (with_reducible refine Ends.count 1 (by cover_count) ?_)
    | (with_reducible refine Ends.count 2 (by cover_count) ?_)
    | (with_reducible refine Ends.count 3 (by cover_count) ?_)
    | (with_reducible refine And.intro ?_ ?_)
    | (intro h; exact absurd h (by decide))
    | (intro h; exfalso;
       simp [State.conditions, State.ordinary, State.tag] at h; done)
    | (intro h; subst h)
    | intro _
    | contradiction
    | (simp only [elisp, State.undoOne, State.goBack])
    | split)

/-- Go through code with state as far as it can be seen to be safe. -/
macro "cover_state" : tactic => `(tactic| repeat' cover_step)

end Cover
