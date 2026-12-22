import Cover.Generated.«tuned-async--drain»

/-! Reads what a dead process left in its pipe.

What is proved is that this Lisp ends.  That one `accept-process-output` ends is
**not**: from a dead process Emacs reads, in C, until the pipe is empty, and a
child of the process may fill it without end.  `tuned-async--count-leftover`, in
the filter, stops that; `tests/tuned-async-tests.el` shows it. -/

set_option linter.unusedVariables false

namespace Cover.Lisp

/-- What a caller has to ensure: nothing. -/
def «tuned-async--drain».pre (proc : Val) (w : World) : Prop := True

/-- What it leaves: what the caller bound is still bound. -/
def «tuned-async--drain».post (proc : Val) (before : World)
    (result : Val) (after : World) : Prop :=
  after.undo = before.undo

/-- The variables that had a value have one. -/
def Kept (w w' : World) : Prop := ∀ x, w.vars x ≠ none → w'.vars x ≠ none

theorem Kept.trans {u v w : World} (h : Kept u v) (h' : Kept v w) : Kept u w :=
  fun x hx => h' x (h x hx)

/-- The rounds go down, whatever happens in them. -/
theorem «tuned-async--drain».loop (E : Emacs) (proc : Val)
    {post : Nat × List Val → World → Prop} {err : Signal → World → Prop}
    (n : Nat) :
    ∀ (l : Int) (w : World), l.toNat ≤ n → w.Ok →
      (∀ v (w' : World), w'.Ok → Kept w w' →
        post (0, [v]) { w' with undo := w.undo }) →
      (∀ f d (w' : World), w'.Ok → Kept w w' →
        err (.foreign f d) { w' with undo := w.undo }) →
      Ends («tuned-async--drain».bb_1 E proc (.int l)) w post err := by
  have over : ∀ (l : Int) (w : World), ¬ 0 < l → w.Ok →
      (∀ v (w' : World), w'.Ok → Kept w w' →
        post (0, [v]) { w' with undo := w.undo }) →
      Ends («tuned-async--drain».bb_1 E proc (.int l)) w post err := by
    intro l w h0 ok hp
    rw [«tuned-async--drain».bb_1]
    simp [elisp, h0]
    exact hp _ w ok fun _ h => h
  induction n with
  | zero => exact fun l w hl ok hp _ => over l w (by omega) ok hp
  | succ n ih =>
      intro l w hl ok hp he
      by_cases h0 : 0 < l
      · rw [«tuned-async--drain».bb_1]
        simp only [Ends.bind_iff]
        refine Ends.lift (v := .t) (by simp [elisp, h0]) ?_
        rw [Ends.ite_iff]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [«tuned-async--drain».bb_4]
        simp only [Ends.bind_iff]
        refine Ends.ask (fun _ k => ?_)
          fun d k => he _ d { w with other := k } ok fun _ h => h
        refine Ends.total (Prim.eq_sym_total _ _) fun _ _ => ?_
        refine Ends.total (Prim.eq_sym_total _ _) fun v _ => ?_
        rw [Ends.ite_iff]
        refine ⟨fun _ => (Ends.pure_iff _ _).mpr
          (hp _ { w with other := k } ok fun _ h => h), fun _ => ?_⟩
        rw [«tuned-async--drain».bb_6]
        simp only [Ends.bind_iff]
        refine Ends.run ok.still (fun v w' ok' _ keep => ?_)
          fun d w' ok' _ keep => he _ d w' ok' keep
        rw [Ends.ite_iff]
        refine ⟨fun _ => (Ends.pure_iff _ _).mpr (hp _ w' ok' keep), fun _ => ?_⟩
        rw [«tuned-async--drain».bb_7]
        simp only [Ends.bind_iff]
        refine Ends.lift (v := .int (l - 1)) (by simp [elisp]) ?_
        exact ih (l - 1) _ (by omega) ok'.still
          (fun v w'' ok'' keep' => hp v w'' ok'' (Kept.trans keep keep'))
          fun f d w'' ok'' keep' => he f d w'' ok'' (Kept.trans keep keep')
      · exact over l w h0 ok hp

/-- For the proofs of the functions that use it: a step like `Ends.run`. -/
theorem «tuned-async--drain».step {E : Emacs} {proc : Val} {w : World} (ok : w.Ok)
    (loaded : w.vars "tuned-async--draining" ≠ none)
    {post : Val → World → Prop} {err : Signal → World → Prop}
    (h : ∀ v (w' : World), w'.Ok → Kept w w' →
      post v { w' with undo := w.undo })
    (he : ∀ f d (w' : World) u, w'.Ok → Kept w w' → Ends.Binding u →
      err (.foreign f d) { w' with undo := u :: w.undo }) :
    Ends («tuned-async--drain» E proc) w post err := by
  simp only [«tuned-async--drain», «tuned-async--drain».bb_0,
    «tuned-async--drain».bb_2, «tuned-async--drain».bb_3,
    «tuned-async--drain».bb_5]
  simp only [Ends.bind_iff]
  refine Ends.bindVar loaded fun f g u hu keep _ => ?_
  refine Ends.handle ?_
  refine «tuned-async--drain».loop E proc 1000 1000 _ (Nat.le_refl _) ok.still ?_ ?_
  · intro v w' ok' keep'
    simp only [Ends.bind_iff]
    refine Ends.unbind (by rfl) (Ends.undoBinding hu fun f' g' keep'' => ?_)
    simp only [unbind_zero, Ends.pure_iff]
    exact h _ ⟨f', g', w'.auto, w'.live, w'.next, w'.current, w.undo, w'.other⟩
      ok'.still fun x hx => keep'' x (keep' x (keep x hx))
  · intro s d w' ok' keep'
    refine ⟨fun v _ => ?_, fun _ =>
      he s d w' u ok' (fun x hx => keep' x (keep x hx)) hu⟩
    refine Ends.count 0 (by simp) ?_
    simp only [unbind_zero, Ends.pure_iff, Ends.bind_iff]
    refine Ends.unbind (by rfl) (Ends.undoBinding hu fun f' g' keep'' => ?_)
    simp only [unbind_zero, Ends.pure_iff]
    exact h _ ⟨f', g', w'.auto, w'.live, w'.next, w'.current, w.undo, w'.other⟩
      ok'.still fun x hx => keep'' x (keep' x (keep x hx))

theorem «tuned-async--drain».covered :
    «tuned-async--drain».Covered «tuned-async--drain».pre
      «tuned-async--drain».post := by
  intro E proc w ok loaded given
  exact «tuned-async--drain».step ok loaded.1 (fun _ _ _ _ => rfl)
    fun f d _ _ _ _ _ => allowed_foreign f d _

theorem «tuned-async--drain».example :
    «tuned-async--drain».Example «tuned-async--drain».pre :=
  ⟨.nil, World.start, World.start_ok,
    by simp [«tuned-async--drain».Loaded, World.start], trivial⟩

/-- Nothing is asked of a caller. -/
theorem «tuned-async--drain».total :
    «tuned-async--drain».Total «tuned-async--drain».pre := fun _ _ _ _ => trivial

end Cover.Lisp
