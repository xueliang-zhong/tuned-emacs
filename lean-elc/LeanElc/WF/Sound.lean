import LeanElc.WF.Check

namespace LeanElc

namespace WF

theorem isBoundary_iff (instrs : List (Nat × Instr × Nat)) (pc : Nat) :
    isBoundary instrs pc = true ↔ ∃ instr next, findInstr instrs pc = some (instr, next) := by
  unfold isBoundary
  cases h : findInstr instrs pc with
  | none => simp
  | some p => rcases p with ⟨instr, next⟩; simp

theorem findInstr_mem : ∀ {instrs : List (Nat × Instr × Nat)} {pc : Nat} {instr : Instr} {next : Nat},
    findInstr instrs pc = some (instr, next) → (pc, instr, next) ∈ instrs := by
  intro instrs pc instr next h
  induction instrs with
  | nil => simp [findInstr] at h
  | cons t rest ih =>
      rcases t with ⟨tpc, ti, tn⟩
      by_cases hc : (tpc == pc) = true
      · simp [findInstr, hc] at h
        rcases h with ⟨rfl, rfl⟩
        have hpc : tpc = pc := by simpa using hc
        subst hpc
        simp
      · simp [findInstr, hc] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Property of a linear-scan entry: decoding at its pc gives its instruction
and next pc. -/
def DecodeOK (c : Code) (t : Nat × Instr × Nat) : Prop :=
  c.decodeAt t.1 = .ok (t.2.1, t.2.2)

theorem linearScanAux_sound (c : Code) :
    ∀ (fuel pc : Nat) (acc res : List (Nat × Instr × Nat)),
      (∀ t ∈ acc, DecodeOK c t) →
      linearScanAux c fuel pc acc = .ok res →
      ∀ t ∈ res, DecodeOK c t := by
  intro fuel
  induction fuel with
  | zero =>
      intro pc acc res hacc h
      simp [linearScanAux] at h
  | succ fuel ih =>
      intro pc acc res hacc h
      simp only [linearScanAux] at h
      by_cases hsize : pc == c.bytes.size
      · simp [hsize] at h
        subst h
        intro t ht
        exact hacc t (List.mem_reverse.mp ht)
      · simp only [hsize, Bool.false_eq_true, ite_false] at h
        by_cases hgt : pc > c.bytes.size
        · simp [hgt] at h
        · simp only [hgt, ite_false] at h
          cases hdec : c.decodeAt pc with
          | error e => simp [hdec] at h
          | ok p =>
              rcases p with ⟨instr, nextPc⟩
              simp only [hdec] at h
              by_cases hbad : nextPc ≤ pc || nextPc > c.bytes.size
              · simp [hbad] at h
              · simp only [hbad, ite_false] at h
                apply ih nextPc ((pc, instr, nextPc) :: acc) res _ h
                intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact hdec
                · exact hacc t ht'

theorem linearScan_sound (c : Code) {instrs : List (Nat × Instr × Nat)}
    (h : linearScan c = .ok instrs) :
    ∀ t ∈ instrs, DecodeOK c t :=
  linearScanAux_sound c (c.bytes.size + 1) 0 [] instrs (by simp) h

theorem decodeAt_of_findInstr {c : Code} {instrs : List (Nat × Instr × Nat)}
    (hscan : linearScan c = .ok instrs)
    {pc : Nat} {instr : Instr} {next : Nat}
    (hfind : findInstr instrs pc = some (instr, next)) :
    c.decodeAt pc = .ok (instr, next) := by
  have hmem := findInstr_mem hfind
  exact linearScan_sound c hscan (pc, instr, next) hmem


def GoodEntry (c : Code) (instrs : List (Nat × Instr × Nat))
    (depths : Nat → Option Nat) (pc d : Nat) : Prop :=
  d ≤ c.maxdepth ∧
  ∃ instr nextPc, findInstr instrs pc = some (instr, nextPc) ∧
    ∃ edges, localCheck c instrs pc d instr nextPc = .ok edges ∧
      ∀ e ∈ edges, depths e.1 = some e.2

def Inv (c : Code) (instrs : List (Nat × Instr × Nat))
    (depths : Nat → Option Nat) (work : List (Nat × Nat)) (done : List Nat) : Prop :=
  depths 0 = some c.args.stackSlots ∧
  (∀ pc d, depths pc = some d →
    (pc ∈ done → GoodEntry c instrs depths pc d) ∧
    (pc ∉ done → (pc, d) ∈ work)) ∧
  (∀ item ∈ work, depths item.1 = some item.2) ∧
  (∀ pc ∈ done, ∃ d, depths pc = some d)

theorem addEdge_ok_cases {c : Code} {instrs : List (Nat × Instr × Nat)}
    {depths depths' : Nat → Option Nat} {target d : Nat} {newItem : Option (Nat × Nat)}
    (h : addEdge c instrs depths target d = .ok (depths', newItem)) :
    isBoundary instrs target = true ∧
    ((depths target = some d ∧ depths' = depths ∧ newItem = none) ∨
     (depths target = none ∧ d ≤ c.maxdepth ∧
      newItem = some (target, d) ∧
      ∀ q, depths' q = if q == target then some d else depths q)) := by
  unfold addEdge at h
  cases hb : isBoundary instrs target with
  | false => simp [hb] at h
  | true =>
      simp only [hb, ite_true] at h
      cases htarget : depths target with
      | none =>
          simp only [htarget] at h
          by_cases hle : d > c.maxdepth
          · simp [hle] at h
          · simp only [hle, ite_false] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, Or.inr ⟨rfl, Nat.le_of_not_gt hle, rfl, fun q => rfl⟩⟩
      | some d' =>
          simp only [htarget] at h
          by_cases heq : (d == d') = true
          · simp only [heq, ite_true] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hdd : d = d' := by simpa using heq
            have ht : some d' = some d := by rw [hdd]
            exact ⟨rfl, Or.inl ⟨ht, rfl, rfl⟩⟩
          · simp only [heq, Bool.false_eq_true, ite_false] at h
            simp at h

theorem addEdges_ok {c : Code} {instrs : List (Nat × Instr × Nat)}
    {edges : List (Nat × Nat)} {depths depths' : Nat → Option Nat}
    {items : List (Nat × Nat)}
    (h : addEdges c instrs edges depths = .ok (depths', items)) :
    (∀ q dq, depths q = some dq → depths' q = some dq) ∧
    (∀ e ∈ edges, depths' e.1 = some e.2) ∧
    (∀ item ∈ items, item ∈ edges ∧ depths' item.1 = some item.2) ∧
    (∀ q dq, depths' q = some dq → depths q = some dq ∨ (q, dq) ∈ items) := by
  induction edges generalizing depths depths' items with
  | nil =>
      simp only [addEdges] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q dq hq; exact hq
      · intro e he; simp at he
      · intro item hi; simp at hi
      · intro q dq hq; exact Or.inl hq
  | cons e rest ih =>
      rcases e with ⟨target, d⟩
      unfold addEdges at h
      cases hadd : addEdge c instrs depths target d with
      | error err => simp [hadd] at h
      | ok pair1 =>
          rcases pair1 with ⟨depths1, newItem⟩
          simp only [hadd] at h
          cases hrest : addEdges c instrs rest depths1 with
          | error err => simp [hrest] at h
          | ok pair2 =>
              rcases pair2 with ⟨depths2, items1⟩
              simp only [hrest] at h
              have ih1 := ih hrest
              have hac := addEdge_ok_cases hadd
              rcases hac with ⟨hb, hcases⟩
              rcases hcases with ⟨htarg, hd1eq, hnone⟩ | ⟨htargNone, hle, hnewSome, hfun⟩
              · -- target already had the same depth; depths unchanged
                subst hd1eq
                simp only [hnone] at h
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro q dq hq
                  exact ih1.1 q dq hq
                · intro e he
                  rcases List.mem_cons.mp he with rfl | hmem
                  · exact ih1.1 target d htarg
                  · exact ih1.2.1 e hmem
                · intro item hi
                  rcases ih1.2.2.1 item hi with ⟨hm, hd⟩
                  exact ⟨List.mem_cons_of_mem _ hm, hd⟩
                · intro q dq hq
                  rcases ih1.2.2.2 q dq hq with hqold | hqnew
                  · exact Or.inl hqold
                  · exact Or.inr hqnew
              · -- a new depth was assigned to target
                cases newItem with
                | none => simp at hnewSome
                | some item =>
                    have hitem : item = (target, d) := by simpa using hnewSome
                    subst item
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have htargetDepth1 : depths1 target = some d := by
                      have := hfun target
                      simpa using this
                    have htargetDepth2 : depths2 target = some d :=
                      ih1.1 target d htargetDepth1
                    have hed : ∀ e ∈ ((target, d) :: rest), depths2 e.1 = some e.2 := by
                      intro e he
                      rcases List.mem_cons.mp he with rfl | hmem
                      · exact htargetDepth2
                      · exact ih1.2.1 e hmem
                    refine ⟨?_, hed, ?_, ?_⟩
                    · intro q dq hq
                      by_cases hqt : q = target
                      · subst hqt
                        rw [htargNone] at hq
                        simp at hq
                      · have hbeq : (q == target) = false := by simp [hqt]
                        have hq1 : depths1 q = some dq := by
                          rw [hfun q]
                          simp [hbeq, hq]
                        exact ih1.1 q dq hq1
                    · intro item' hm
                      rcases List.mem_cons.mp hm with rfl | hmem
                      · exact ⟨by simp, htargetDepth2⟩
                      · rcases ih1.2.2.1 item' hmem with ⟨he, hd⟩
                        exact ⟨List.mem_cons_of_mem _ he, hd⟩
                    · intro q dq hq
                      rcases ih1.2.2.2 q dq hq with hqold1 | hqnew1
                      · by_cases hqt : q = target
                        · subst hqt
                          have hdq : dq = d := by
                            have hsome : some dq = some d := by
                              rw [← hqold1, htargetDepth1]
                            exact Option.some.inj hsome
                          subst hdq
                          exact Or.inr (by simp)
                        · have hbeq : (q == target) = false := by simp [hqt]
                          have hqold : depths q = some dq := by
                            rw [hfun q] at hqold1
                            simp [hbeq] at hqold1
                            exact hqold1
                          exact Or.inl hqold
                      · exact Or.inr (List.mem_cons_of_mem _ hqnew1)


theorem goodEntry_mono {c : Code} {instrs : List (Nat × Instr × Nat)}
    {d1 d2 : Nat → Option Nat} {pc d : Nat}
    (h : GoodEntry c instrs d1 pc d)
    (hmono : ∀ q dq, d1 q = some dq → d2 q = some dq) :
    GoodEntry c instrs d2 pc d := by
  rcases h with ⟨hle, instr, nextPc, hfind, edges, hloc, hedge⟩
  refine ⟨hle, instr, nextPc, hfind, edges, hloc, ?_⟩
  intro e he
  exact hmono e.1 e.2 (hedge e he)

theorem wfLoop_sound (c : Code) (instrs : List (Nat × Instr × Nat)) :
    ∀ (fuel : Nat) (work : List (Nat × Nat)) (depths : Nat → Option Nat)
      (done : List Nat) (info : WFInfo),
      Inv c instrs depths work done →
      wfLoop c instrs fuel work depths done = .ok info →
      info.instrs = instrs ∧
      info.depthAt 0 = some c.args.stackSlots ∧
      ∀ pc d, info.depthAt pc = some d →
        GoodEntry c instrs info.depthAt pc d := by
  intro fuel
  induction fuel with
  | zero =>
      intro work depths done info hinv h
      simp [wfLoop] at h
  | succ fuel ih =>
      intro work depths done info hinv h
      cases work with
      | nil =>
          simp only [wfLoop] at h
          simp only [Except.ok.injEq] at h
          subst h
          refine ⟨rfl, hinv.1, ?_⟩
          intro pc d hd
          have hparts := hinv.2.1 pc d hd
          by_cases hmem : pc ∈ done
          · exact hparts.1 hmem
          · have := hparts.2 hmem
            simp at this
      | cons item restWork =>
          rcases item with ⟨pc, d⟩
          simp only [wfLoop] at h
          cases hcontains : done.contains pc with
          | true =>
              simp only [hcontains, ite_true] at h
              have hpcDone : pc ∈ done := by simpa using hcontains
              have hinv' : Inv c instrs depths restWork done := by
                refine ⟨hinv.1, ?_, ?_, hinv.2.2.2⟩
                · intro q dq hq
                  have hparts := hinv.2.1 q dq hq
                  refine ⟨hparts.1, ?_⟩
                  intro hqNotDone
                  have hmem := hparts.2 hqNotDone
                  rcases List.mem_cons.mp hmem with heq | hrest
                  · exfalso
                    have hqp : q = pc := congrArg Prod.fst heq
                    apply hqNotDone
                    rwa [hqp]
                  · exact hrest
                · intro it hit
                  exact hinv.2.2.1 it (List.mem_cons_of_mem _ hit)
              exact ih restWork depths done info hinv' h
          | false =>
              simp only [hcontains, Bool.false_eq_true, ite_false] at h
              have hpcNotDone : pc ∉ done := by
                intro hmem
                have hcont : done.contains pc = true := by simpa using hmem
                rw [hcontains] at hcont
                simp at hcont
              have hpcDepth : depths pc = some d :=
                hinv.2.2.1 (pc, d) (by simp)
              cases hfind : findInstr instrs pc with
              | none => simp [hfind] at h
              | some p =>
                  rcases p with ⟨instr, nextPc⟩
                  simp only [hfind] at h
                  by_cases hover : d > c.maxdepth
                  · simp [hover] at h
                  · simp only [hover, ite_false] at h
                    cases hlocal : localCheck c instrs pc d instr nextPc with
                    | error e => simp [hlocal] at h
                    | ok edges =>
                        simp only [hlocal] at h
                        cases hadd : addEdges c instrs edges depths with
                        | error e => simp [hadd] at h
                        | ok pair =>
                            rcases pair with ⟨depths', newItems⟩
                            simp only [hadd] at h
                            have hae := addEdges_ok hadd
                            obtain ⟨hpres, hedges, hitems, hsrc⟩ := hae
                            have hpcDepth' : depths' pc = some d :=
                              hpres pc d hpcDepth
                            have hinv' : Inv c instrs depths'
                                (newItems ++ restWork) (pc :: done) := by
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · exact hpres 0 c.args.stackSlots hinv.1
                              · intro q dq hq'
                                refine ⟨?_, ?_⟩
                                · intro hqDone
                                  rcases List.mem_cons.mp hqDone with hqpc | hqold
                                  · have hqeq : q = pc := hqpc
                                    subst hqeq
                                    have hdq : dq = d := by
                                      have hsome : some dq = some d := by
                                        rw [← hq', hpcDepth']
                                      exact Option.some.inj hsome
                                    subst hdq
                                    refine ⟨Nat.le_of_not_gt hover, instr, nextPc, hfind,
                                      edges, hlocal, ?_⟩
                                    intro e he
                                    exact hedges e he
                                  · have hdom := hinv.2.2.2 q hqold
                                    rcases hdom with ⟨d0, hd0⟩
                                    have hd0' := hpres q d0 hd0
                                    have hdq : d0 = dq := by
                                      have hsome : some d0 = some dq := by
                                        rw [← hd0', hq']
                                      exact Option.some.inj hsome
                                    rw [hdq] at hd0
                                    have hgood := (hinv.2.1 q dq hd0).1 hqold
                                    exact goodEntry_mono hgood hpres
                                · intro hqNotDone
                                  have hqNotDoneOld : q ∉ done := by
                                    intro hm
                                    apply hqNotDone
                                    exact List.mem_cons_of_mem _ hm
                                  have hqNotPc : q ≠ pc := by
                                    intro hqpc
                                    subst hqpc
                                    apply hqNotDone
                                    exact List.mem_cons_self
                                  rcases hsrc q dq hq' with hqold | hqnew
                                  · have hmem := (hinv.2.1 q dq hqold).2 hqNotDoneOld
                                    rcases List.mem_cons.mp hmem with heq | hrest
                                    · exfalso
                                      have hqp : q = pc := congrArg Prod.fst heq
                                      exact hqNotPc hqp
                                    · exact List.mem_append_right _ hrest
                                  · exact List.mem_append_left _ hqnew
                              · intro it hit
                                rcases List.mem_append.mp hit with hnew | hrest
                                · exact (hitems it hnew).2
                                · exact hpres it.1 it.2 (hinv.2.2.1 it (List.mem_cons_of_mem _ hrest))
                              · intro q hqDone
                                rcases List.mem_cons.mp hqDone with hqpc | hqold
                                · subst hqpc
                                  exact ⟨d, hpcDepth'⟩
                                · rcases hinv.2.2.2 q hqold with ⟨d0, hd0⟩
                                  exact ⟨d0, hpres q d0 hd0⟩
                            have hres := ih (newItems ++ restWork) depths' (pc :: done) info hinv' h
                            exact hres

end WF

theorem inv_init (c : Code) (instrs : List (Nat × Instr × Nat)) :
    WF.Inv c instrs
      (fun q => if q == 0 then some c.args.stackSlots else none)
      [(0, c.args.stackSlots)] [] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro pc d hd
    refine ⟨?_, ?_⟩
    · intro hmem
      simp at hmem
    · intro _
      by_cases hpc : pc = 0
      · subst hpc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hd
        subst hd
        simp
      · have hbeq : (pc == 0) = false := by simp [hpc]
        simp [hbeq] at hd
  · intro item hit
    simp only [List.mem_singleton] at hit
    subst hit
    simp
  · intro pc hmem
    simp at hmem

theorem checkWF_sound (c : Code) {info : WFInfo}
    (h : WF.checkWF c = .ok info) : WellFormed c info := by
  unfold WF.checkWF at h
  cases hscan : WF.linearScan c with
  | error e => simp [hscan] at h
  | ok instrs =>
      simp only [hscan] at h
      by_cases hempty : instrs.isEmpty
      · simp [hempty] at h
      · simp only [hempty, Bool.false_eq_true, ite_false] at h
        by_cases hover : c.args.stackSlots > c.maxdepth
        · simp [hover] at h
        · simp only [hover, ite_false] at h
          have hinv := inv_init c instrs
          have hloop := WF.wfLoop_sound c instrs (c.bytes.size + 1)
            [(0, c.args.stackSlots)]
            (fun q => if q == 0 then some c.args.stackSlots else none)
            [] info hinv h
          obtain ⟨hinstrs, hd0, hgood⟩ := hloop
          refine ⟨?_, hd0, ?_⟩
          · rw [hinstrs]
            exact hscan
          · intro pc d hd
            have hg := hgood pc d hd
            rw [hinstrs]
            exact hg


/-- Stack requirements extracted from local verification. -/
def InstrStackOK (d : Nat) : Instr → Prop
  | .stackRef n => n < d
  | .stackSet n => n < d ∧ 1 ≤ d
  | .discard => 1 ≤ d
  | .discardN n preserve => (if preserve then n + 1 else n) ≤ d
  | .dup => 1 ≤ d
  | .constant _ => True
  | .goto _ => True
  | .gotoIfNil _ | .gotoIfNotNil _ => 1 ≤ d
  | .gotoIfNilElsePop _ | .gotoIfNotNilElsePop _ => 1 ≤ d
  | .ret => 1 ≤ d
  | .call nargs => nargs + 1 ≤ d
  | .switch => 2 ≤ d
  | .car | .cdr | .carSafe | .cdrSafe | .isNot | .consp | .symbolp
  | .listp | .stringp | .integerp | .numberp | .add1 | .sub1 | .negate
  | .length | .symbolValue | .symbolFunction | .nreverse => 1 ≤ d
  | .eq | .memq | .member | .assq | .equal | .nth | .nthcdr
  | .plus | .diff | .mult | .quo | .rem | .numEq | .gtr | .lss
  | .leq | .geq | .max | .min | .aref | .elt | .cons | .concat2
  | .stringEq | .stringLt | .setcar | .setcdr | .nconc => 2 ≤ d
  | .aset | .substring | .concat3 => 3 ≤ d
  | .concat4 => 4 ≤ d
  | .list1 => 1 ≤ d
  | .list2 => 2 ≤ d
  | .list3 => 3 ≤ d
  | .list4 => 4 ≤ d
  | .listN n => n ≤ d
  | .concatN n => n ≤ d
  | .varref _ => True
  | .varset _ | .varbind _ => 1 ≤ d
  | .unbind _ | .pophandler => True
  | .pushcatch _ | .pushconditioncase _ => 1 ≤ d
  | .unwindProtect => 1 ≤ d
  | .set | .fset | .get => 2 ≤ d
  | .raw _ _ => True

theorem localCheck_stackOK {c : Code} {instrs : List (Nat × Instr × Nat)}
    {pc d nextPc : Nat} {instr : Instr} {edges : List (Nat × Nat)}
    (h : WF.localCheck c instrs pc d instr nextPc = .ok edges) :
    InstrStackOK d instr := by
  cases instr with
  | stackRef n =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : n < d
    · exact hc
    · simp [hc] at h
  | stackSet n =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hc : n < d ∧ 1 ≤ d
    · exact hc
    · simp [hc] at h
  | discard =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | discardN n preserveTos =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : (if preserveTos then n + 1 else n) ≤ d
    · exact hc
    · simp [hc, WF.need] at h
  | dup =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | constant idx =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial
  | goto target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial
  | gotoIfNil target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | gotoIfNotNil target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | gotoIfNilElsePop target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | gotoIfNotNilElsePop target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | ret =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | call nargs =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : nargs + 1 ≤ d
    · exact hc
    · simp [hc] at h
  | switch =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | car =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | cdr =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | cons =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | list1 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | list2 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | list3 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 3 ≤ d
    · exact hc
    · simp [hc] at h
  | list4 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 4 ≤ d
    · exact hc
    · simp [hc] at h
  | listN n =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : n ≤ d
    · exact hc
    · simp [hc] at h
  | nth =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | nthcdr =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | eq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | memq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | isNot =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | consp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | symbolp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | listp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | stringp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | integerp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | numberp =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | sub1 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | add1 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | numEq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | gtr =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | lss =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | leq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | geq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | diff =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | negate =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | plus =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | max =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | min =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | mult =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | length =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | aref =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | aset =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 3 ≤ d
    · exact hc
    · simp [hc] at h
  | elt =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | substring =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 3 ≤ d
    · exact hc
    · simp [hc] at h
  | concat2 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | concat3 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 3 ≤ d
    · exact hc
    · simp [hc] at h
  | concat4 =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 4 ≤ d
    · exact hc
    · simp [hc] at h
  | concatN n =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : n ≤ d
    · exact hc
    · simp [hc] at h
  | equal =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | assq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | member =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | nreverse =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | stringEq =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | stringLt =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | carSafe =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | cdrSafe =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | setcar =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | setcdr =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | nconc =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | quo =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | rem =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | varref idx =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial
  | varset idx =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · cases hcv : WF.checkVar c pc idx with
      | error e => simp [hcv] at h
      | ok u =>
          simp only [hcv] at h
          simp [WF.need, hc] at h
  | varbind idx =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · cases hcv : WF.checkVar c pc idx with
      | error e => simp [hcv] at h
      | ok u =>
          simp only [hcv] at h
          simp [WF.need, hc] at h
  | unbind n =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial
  | pophandler =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial
  | pushconditioncase target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | pushcatch target =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | unwindProtect =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | symbolValue =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | symbolFunction =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 1 ≤ d
    · exact hc
    · simp [hc] at h
  | set =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | fset =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | get =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    simp only [InstrStackOK]
    by_cases hc : 2 ≤ d
    · exact hc
    · simp [hc] at h
  | raw op name =>
    simp only [WF.localCheck, WF.need, WF.edgeTo, WF.checkConst, WF.checkVar, bind, Except.bind, pure, Except.pure] at h
    trivial

def isStackUnderflowOutcome : Outcome → Bool
  | .stuck (.stackUnderflow _ _ _) => true
  | _ => false

theorem popN_isSome (f : Frame) (n : Nat) (h : n ≤ f.stack.size) :
    ∃ r, Step.popN f n = some r := by
  unfold Step.popN
  simp [h]

theorem array_back?_isSome {α : Type _} {xs : Array α} (h : 0 < xs.size) :
    ∃ v, xs.back? = some v := by
  cases hb : xs.back? with
  | none =>
      rw [Array.back?_eq_none_iff] at hb
      subst hb
      simp at h
  | some v => exact ⟨v, rfl⟩

theorem frame_pop?_isSome (f : Frame) (h : 0 < f.stack.size) :
    ∃ r, f.pop? = some r := by
  unfold Frame.pop?
  rcases array_back?_isSome h with ⟨v, hv⟩
  simp [hv]

theorem frame_ref?_isSome (f : Frame) (n : Nat) (h : n < f.stack.size) :
    ∃ v, f.ref? n = some v := by
  unfold Frame.ref?
  simp [h]

theorem applyPrimOutcome_safe (σ : State) (p : PrimOutcome) (o : Outcome)
    (h : Step.applyPrimOutcome σ p = .finished o) :
    isStackUnderflowOutcome o = false := by
  cases p with
  | value v σ' =>
      cases hfr : σ'.frames with
      | nil =>
          simp [Step.applyPrimOutcome, hfr, Step.stuckOutcome] at h
          rw [← h]
          rfl
      | cons f rest =>
          simp [Step.applyPrimOutcome, hfr] at h
  | signal sym data σ' =>
      simp [Step.applyPrimOutcome] at h
  | throw tag v σ' =>
      simp [Step.applyPrimOutcome] at h
  | stuck why =>
      simp [Step.applyPrimOutcome, Step.stuckOutcome] at h
      rw [← h]
      rfl

theorem execPrim1_safe (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    (h : 1 ≤ f.stack.size) :
    ∀ o, Step.execPrim1 σ f prim = .finished o → isStackUnderflowOutcome o = false := by
  intro o hfin
  rcases popN_isSome f 1 h with ⟨r, hr⟩
  rcases r with ⟨vals, f'⟩
  unfold Step.execPrim1 at hfin
  rw [hr] at hfin
  cases vals with
  | nil =>
      simp [Step.stuckOutcome] at hfin
      rw [← hfin]
      rfl
  | cons x xs =>
      cases xs with
      | nil =>
          have hfin' : Step.applyPrimOutcome (Step.setHead σ f') (prim (Step.setHead σ f') [x]) = .finished o := by
            simpa using hfin
          exact applyPrimOutcome_safe _ _ _ hfin'
      | cons y ys =>
          simp [Step.stuckOutcome] at hfin
          rw [← hfin]
          rfl

theorem execPrim2_safe (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    (h : 2 ≤ f.stack.size) :
    ∀ o, Step.execPrim2 σ f prim = .finished o → isStackUnderflowOutcome o = false := by
  intro o hfin
  rcases popN_isSome f 2 h with ⟨r, hr⟩
  rcases r with ⟨vals, f'⟩
  unfold Step.execPrim2 at hfin
  rw [hr] at hfin
  exact applyPrimOutcome_safe _ _ _ (by simpa using hfin)

theorem execPrim3_safe (σ : State) (f : Frame) (prim : State → List Val → PrimOutcome)
    (h : 3 ≤ f.stack.size) :
    ∀ o, Step.execPrim3 σ f prim = .finished o → isStackUnderflowOutcome o = false := by
  intro o hfin
  rcases popN_isSome f 3 h with ⟨r, hr⟩
  rcases r with ⟨vals, f'⟩
  unfold Step.execPrim3 at hfin
  rw [hr] at hfin
  exact applyPrimOutcome_safe _ _ _ (by simpa using hfin)

theorem execPrimN_safe (σ : State) (f : Frame) (n : Nat)
    (prim : State → List Val → PrimOutcome) (h : n ≤ f.stack.size) :
    ∀ o, Step.execPrimN σ f n prim = .finished o → isStackUnderflowOutcome o = false := by
  intro o hfin
  rcases popN_isSome f n h with ⟨r, hr⟩
  rcases r with ⟨vals, f'⟩
  unfold Step.execPrimN at hfin
  rw [hr] at hfin
  exact applyPrimOutcome_safe _ _ _ (by simpa using hfin)

theorem step_execListOp_safe (σ : State) (pc : Nat) (f : Frame) (n : Nat)
    (h : n ≤ f.stack.size) :
    ∀ o, Step.execListOp σ pc f n = .finished o → isStackUnderflowOutcome o = false := by
  intro o hfin
  unfold Step.execListOp at hfin
  rcases popN_isSome f n h with ⟨r, hr⟩
  rcases r with ⟨vals, f'⟩
  rw [hr] at hfin
  simp at hfin

theorem pushFrame_safe (σ : State) (code : Code) (args : List Val)
    (cleanup : Bool) (pausedMode : ExecMode) :
    ∀ o, Step.pushFrame σ code args cleanup pausedMode = .finished o →
      isStackUnderflowOutcome o = false := by
  intro o h
  unfold Step.pushFrame at h
  cases hacc : code.args.accepts args.length with
  | false =>
      simp only [hacc, Bool.not_false, ite_true] at h
      exact applyPrimOutcome_safe _ _ _ h
  | true =>
      simp only [hacc, Bool.not_true, Bool.false_eq_true, ite_false] at h
      by_cases hdepth : (Step.calleeStack σ code args).snd.evalDepth + 1 > defaultMaxEvalDepth
      · simp only [hdepth, ite_true] at h
        exact applyPrimOutcome_safe _ _ _ h
      · simp only [hdepth, ite_false] at h
        simp at h
theorem StepResult.running_ne_finished (a : State) (o : Outcome) :
    StepResult.running a ≠ .finished o := by
  intro h; cases h

theorem callValue_safe (σ : State) (fnVal : Val) (args : List Val)
    (cleanup : Bool) (pausedMode : ExecMode) :
    ∀ o, Step.callValue σ fnVal args cleanup pausedMode = .finished o →
      isStackUnderflowOutcome o = false := by
  intro o h
  unfold Step.callValue at h
  have hbadPointer : ∀ (p : Ptr),
      Step.stuckOutcome (StuckReason.badPointer p) = .finished o →
      isStackUnderflowOutcome o = false := by
    intro p hst
    simp only [Step.stuckOutcome] at hst
    injection hst with ho
    subst ho
    rfl
  have hbadObject : ∀ (tag : String),
      Step.stuckOutcome (StuckReason.badObject tag) = .finished o →
      isStackUnderflowOutcome o = false := by
    intro tag hst
    simp only [Step.stuckOutcome] at hst
    injection hst with ho
    subst ho
    rfl
  cases fnVal with
  | int n =>
      simp only at h
      exact applyPrimOutcome_safe _ _ _ h
  | float bits =>
      simp only at h
      exact applyPrimOutcome_safe _ _ _ h
  | sym id =>
      cases hfc : σ.syms.getFunctionCell? id with
      | some opt =>
          cases opt with
          | some fv =>
              simp only [hfc] at h
              cases fv with
              | int n =>
                  simp only [hfc] at h
                  exact applyPrimOutcome_safe _ _ _ h
              | float bits =>
                  simp only [hfc] at h
                  exact applyPrimOutcome_safe _ _ _ h
              | sym s =>
                  simp only [hfc] at h
                  exact applyPrimOutcome_safe _ _ _ h
              | ref p =>
                  cases hp : σ.heap[p]? with
                  | none =>
                      simp only [hfc, hp] at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | some obj =>
                      cases obj with
                      | cons car cdr =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | str bytes mb =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | vec elems =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | record elems =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | hash test entries =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | bcfn code =>
                          simp only [hp] at h
                          exact pushFrame_safe _ _ _ _ _ o h
                      | closure code captured =>
                          simp only [hp] at h
                          exact pushFrame_safe _ _ _ _ _ o h
                      | opaqueVal tag =>
                          simp only [hp] at h
                          exact applyPrimOutcome_safe _ _ _ h
          | none =>
              simp only [hfc] at h
              cases hname : σ.syms.name? id with
              | none =>
                  simp only [hname] at h
                  exact hbadObject _ h
              | some name =>
                  simp only [hname] at h
                  cases hprim : lookupPrim name with
                  | none =>
                      simp only [hprim] at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | some entry =>
                      simp only [hprim] at h
                      split at h <;> try split at h <;> exact applyPrimOutcome_safe _ _ _ h
      | none =>
          simp only [hfc] at h
          cases hname : σ.syms.name? id with
          | none =>
              simp only [hname] at h
              exact hbadObject _ h
          | some name =>
              simp only [hname] at h
              cases hprim : lookupPrim name with
              | none =>
                  simp only [hprim] at h
                  exact applyPrimOutcome_safe _ _ _ h
              | some entry =>
                  simp only [hprim] at h
                  split at h <;> try split at h <;> exact applyPrimOutcome_safe _ _ _ h
  | ref p =>
      cases hp : σ.heap[p]? with
      | none =>
          simp only [hp] at h
          exact hbadPointer p h
      | some obj =>
          cases obj with
          | cons car cdr =>
              simp only [hp] at h
              exact applyPrimOutcome_safe _ _ _ h
          | str bytes mb =>
              simp only [hp] at h
              exact applyPrimOutcome_safe _ _ _ h
          | vec elems =>
              simp only [hp] at h
              exact applyPrimOutcome_safe _ _ _ h
          | record elems =>
              simp only [hp] at h
              exact applyPrimOutcome_safe _ _ _ h
          | hash test entries =>
              simp only [hp] at h
              exact applyPrimOutcome_safe _ _ _ h
          | bcfn code =>
              simp only [hp] at h
              exact pushFrame_safe _ _ _ _ _ o h
          | closure code captured =>
              simp only [hp] at h
              exact pushFrame_safe _ _ _ _ _ o h
          | opaqueVal tag =>
              simp only [hp] at h
              by_cases htag : (tag == "prim:make-closure") = true
              · simp only [htag, ite_true] at h
                exact applyPrimOutcome_safe _ _ _ h
              · simp only [htag, Bool.false_eq_true, ite_false] at h
                simp only [Step.stuckOutcome] at h
                injection h with ho
                subst ho
                rfl

theorem execFuncall_safe (σ : State) (fn : Val) (args : List Val) :
    ∀ o, Step.execFuncall σ fn args = .finished o →
      isStackUnderflowOutcome o = false := by
  intro o h
  unfold Step.execFuncall at h
  cases args with
  | nil => exact applyPrimOutcome_safe _ _ _ h
  | cons f as =>
      simp only at h
      exact callValue_safe σ f as false .run o h

theorem execApply_safe (σ : State) (fn : Val) (args : List Val) :
    ∀ o, Step.execApply σ fn args = .finished o →
      isStackUnderflowOutcome o = false := by
  intro o h
  unfold Step.execApply at h
  cases args with
  | nil => exact applyPrimOutcome_safe _ _ _ h
  | cons f rest =>
      simp only at h
      cases hlast : rest.getLast? with
      | none =>
          simp only [hlast] at h
          exact applyPrimOutcome_safe _ _ _ h
      | some last =>
          simp only [hlast] at h
          try dsimp only at h
          cases last with
          | int n => try dsimp only at h; exact applyPrimOutcome_safe _ _ _ h
          | float bits => try dsimp only at h; exact applyPrimOutcome_safe _ _ _ h
          | sym s =>
              try dsimp only at h
              by_cases hs : s = 0
              · have h' : Step.callValue σ f (rest.dropLast) false .run = .finished o := by
                  simpa [hs] using h
                exact callValue_safe σ f (rest.dropLast) false .run o h'
              · have h' : Step.applyPrimOutcome σ (Prim.wrongType σ "listp" (.sym s)) = .finished o := by
                  simpa [hs] using h
                exact applyPrimOutcome_safe _ _ _ h'
          | ref p =>
              try dsimp only at h
              cases hp : σ.heap[p]? with
              | none =>
                  simp only [hp] at h
                  try dsimp only at h
                  exact applyPrimOutcome_safe _ _ _ h
              | some obj =>
                  cases obj with
                  | cons car cdr =>
                      simp only [hp] at h
                      try dsimp only at h
                      cases hle : listElems? σ.heap (.ref p) with
                      | none =>
                          simp only [hle] at h
                          exact applyPrimOutcome_safe _ _ _ h
                      | some es =>
                          simp only [hle] at h
                          exact callValue_safe σ f (rest.dropLast ++ es) false .run o h
                  | str bytes mb =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | vec elems =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | record elems =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | hash test entries =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | bcfn code =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | closure code captured =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h
                  | opaqueVal tag =>
                      simp only [hp] at h
                      try dsimp only at h
                      exact applyPrimOutcome_safe _ _ _ h

theorem execCall_safe (σ : State) (fn : Val) (args : List Val) :
    ∀ o, Step.execCall σ fn args = .finished o →
      isStackUnderflowOutcome o = false := by
  intro o h
  unfold Step.execCall at h
  cases fn with
  | int n =>
      simp only at h
      exact callValue_safe σ (.int n) args false .run o h
  | float bits =>
      simp only at h
      exact callValue_safe σ (.float bits) args false .run o h
  | ref p =>
      simp only at h
      exact callValue_safe σ (.ref p) args false .run o h
  | sym id =>
      cases hfc : σ.syms.getFunctionCell? id with
      | some opt =>
          cases opt with
          | some fv =>
              simp only [hfc] at h
              exact callValue_safe σ (.sym id) args false .run o h
          | none =>
              simp only [hfc] at h
              cases hname : σ.syms.name? id with
              | none =>
                  simp only [hname] at h
                  exact callValue_safe σ (.sym id) args false .run o h
              | some name =>
                  simp only [hname] at h
                  split at h
                  · exact execFuncall_safe σ (.sym id) args o h
                  · exact execApply_safe σ (.sym id) args o h
                  · exact callValue_safe σ (.sym id) args false .run o h
      | none =>
          simp only [hfc] at h
          cases hname : σ.syms.name? id with
          | none =>
              simp only [hname] at h
              exact callValue_safe σ (.sym id) args false .run o h
          | some name =>
              simp only [hname] at h
              split at h
              · exact execFuncall_safe σ (.sym id) args o h
              · exact execApply_safe σ (.sym id) args o h
              · exact callValue_safe σ (.sym id) args false .run o h

theorem execInstr_safe (σ : State) (pc : Nat) (f : Frame) (instr : Instr)
    (hok : InstrStackOK f.stack.size instr) :
    ∀ o, Step.execInstr σ pc f instr = .finished o →
      isStackUnderflowOutcome o = false := by
  cases instr with
  | stackRef n =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases frame_ref?_isSome f n hok with ⟨v, hv⟩
    simp only [Step.execInstr, hv] at h
    exact (StepResult.running_ne_finished _ _ h).elim
  | stackSet n =>
    simp only [InstrStackOK] at hok
    intro o h
    have hpos : 0 < f.stack.size := by omega
    rcases array_back?_isSome (xs := f.stack) hpos with ⟨v, hv⟩
    simp only [Step.execInstr, hok.1, hv] at h
    exact (StepResult.running_ne_finished _ _ h).elim
  | discard =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases frame_pop?_isSome f (by omega) with ⟨r, hr⟩
    rcases r with ⟨v, f1⟩
    simp only [Step.execInstr, hr] at h
    exact (StepResult.running_ne_finished _ _ h).elim
  | discardN n preserveTos =>
    cases preserveTos with
    | false =>
        simp only [InstrStackOK, Bool.false_eq_true, ite_false] at hok
        intro o h
        simp only [Step.execInstr, Bool.false_eq_true, ite_false] at h
        simp only [hok, ite_true] at h
        exact (StepResult.running_ne_finished _ _ h).elim
    | true =>
        simp only [InstrStackOK, ite_true] at hok
        intro o h
        simp only [Step.execInstr, ite_true] at h
        simp only [hok, ite_true] at h
        exact (StepResult.running_ne_finished _ _ h).elim
  | dup =>
    simp only [InstrStackOK] at hok
    intro o h
    have hpos : 0 < f.stack.size := by omega
    rcases array_back?_isSome (xs := f.stack) hpos with ⟨v, hv⟩
    simp only [Step.execInstr, hv] at h
    exact (StepResult.running_ne_finished _ _ h).elim
  | constant idx =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | goto target =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | gotoIfNil target =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases frame_pop?_isSome f (by omega) with ⟨r, hr⟩
    rcases r with ⟨v, f1⟩
    simp only [Step.execInstr, hr] at h
    by_cases hc : v.isNil
    · simp only [hc, ite_true, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
    · simp only [hc, ite_false, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
  | gotoIfNotNil target =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases frame_pop?_isSome f (by omega) with ⟨r, hr⟩
    rcases r with ⟨v, f1⟩
    simp only [Step.execInstr, hr] at h
    by_cases hc : v.isTruthy
    · simp only [hc, ite_true, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
    · simp only [hc, ite_false, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
  | gotoIfNilElsePop target =>
    simp only [InstrStackOK] at hok
    intro o h
    have hpos : 0 < f.stack.size := by omega
    rcases array_back?_isSome (xs := f.stack) hpos with ⟨v, hv⟩
    simp only [Step.execInstr, hv] at h
    by_cases hc : v.isNil
    · simp only [hc, ite_true, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
    · simp only [hc, ite_false, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
  | gotoIfNotNilElsePop target =>
    simp only [InstrStackOK] at hok
    intro o h
    have hpos : 0 < f.stack.size := by omega
    rcases array_back?_isSome (xs := f.stack) hpos with ⟨v, hv⟩
    simp only [Step.execInstr, hv] at h
    by_cases hc : v.isTruthy
    · simp only [hc, ite_true, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
    · simp only [hc, ite_false, Step.setHead] at h
      exact (StepResult.running_ne_finished _ _ h).elim
  | ret =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases frame_pop?_isSome f (by omega) with ⟨r, hr⟩
    rcases r with ⟨v, f1⟩
    simp only [Step.execInstr, hr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | call nargs =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f (nargs + 1) hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        simp only [Step.stuckOutcome] at h
        injection h with ho
        subst ho
        rfl
    | cons fn actualArgs =>
        try dsimp only at h
        exact execCall_safe _ fn actualArgs o h
  | switch =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 2 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | car =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primCar hok o h
  | cdr =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primCdr hok o h
  | cons =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primCons hok o h
  | list1 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact step_execListOp_safe σ pc f 1 hok o h
  | list2 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact step_execListOp_safe σ pc f 2 hok o h
  | list3 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact step_execListOp_safe σ pc f 3 hok o h
  | list4 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact step_execListOp_safe σ pc f 4 hok o h
  | listN n =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact step_execListOp_safe σ pc f n hok o h
  | nth =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primNth hok o h
  | nthcdr =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primNthcdr hok o h
  | eq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primEq hok o h
  | memq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primMemq hok o h
  | isNot =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primNot hok o h
  | consp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primConsp hok o h
  | symbolp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primSymbolp hok o h
  | listp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primListp hok o h
  | stringp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primStringp hok o h
  | integerp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primIntegerp hok o h
  | numberp =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primNumberp hok o h
  | sub1 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primSub1 hok o h
  | add1 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primAdd1 hok o h
  | numEq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primNumEq hok o h
  | gtr =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primGt hok o h
  | lss =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primLt hok o h
  | leq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primLe hok o h
  | geq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primGe hok o h
  | diff =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primDiff hok o h
  | negate =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primNegate hok o h
  | plus =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primPlus hok o h
  | max =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primMax hok o h
  | min =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primMin hok o h
  | mult =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primMult hok o h
  | length =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primLength hok o h
  | aref =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primAref hok o h
  | aset =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim3_safe σ f Prim.primAset hok o h
  | elt =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primElt hok o h
  | substring =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrimN_safe σ f 3 Prim.primSubstring hok o h
  | concat2 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrimN_safe σ f 2 Prim.primConcat hok o h
  | concat3 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrimN_safe σ f 3 Prim.primConcat hok o h
  | concat4 =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrimN_safe σ f 4 Prim.primConcat hok o h
  | concatN n =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrimN_safe σ f n Prim.primConcat hok o h
  | equal =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primEqual hok o h
  | assq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primAssq hok o h
  | member =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primMember hok o h
  | nreverse =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primNreverse hok o h
  | stringEq =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primStringEq hok o h
  | stringLt =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primStringLt hok o h
  | carSafe =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primCarSafe hok o h
  | cdrSafe =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primCdrSafe hok o h
  | setcar =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primSetcar hok o h
  | setcdr =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primSetcdr hok o h
  | nconc =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primNconc hok o h
  | quo =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primQuo hok o h
  | rem =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primRem hok o h
  | varref idx =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | varset idx =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 1 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | varbind idx =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 1 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | unbind n =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | pophandler =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)
  | pushconditioncase target =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 1 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | pushcatch target =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 1 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | unwindProtect =>
    simp only [InstrStackOK] at hok
    intro o h
    rcases popN_isSome f 1 hok with ⟨r, hr⟩
    rcases r with ⟨vals, f1⟩
    simp only [Step.execInstr] at h
    rw [hr] at h
    cases vals with
    | nil =>
        try dsimp only at h
        repeat (first
          | exact (StepResult.running_ne_finished _ _ h).elim
          | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
          | (injection h with ho; subst ho; rfl)
          | (exfalso; simp_all; done)
          | split at h)
    | cons x xs =>
        cases xs with
        | nil =>
            try dsimp only at h
            repeat (first
              | exact (StepResult.running_ne_finished _ _ h).elim
              | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
              | (injection h with ho; subst ho; rfl)
              | (exfalso; simp_all; done)
              | split at h)
        | cons y ys =>
            cases ys with
            | nil =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
            | cons z zs =>
                try dsimp only at h
                repeat (first
                  | exact (StepResult.running_ne_finished _ _ h).elim
                  | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
                  | (injection h with ho; subst ho; rfl)
                  | (exfalso; simp_all; done)
                  | split at h)
  | symbolValue =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primSymbolValue hok o h
  | symbolFunction =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim1_safe σ f Prim.primSymbolFunction hok o h
  | set =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primSet hok o h
  | fset =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primFset hok o h
  | get =>
    simp only [InstrStackOK] at hok
    intro o h
    simp only [Step.execInstr] at h
    exact execPrim2_safe σ f Prim.primGet hok o h
  | raw op name =>
    intro o h
    simp only [Step.execInstr] at h
    repeat (first
      | exact (StepResult.running_ne_finished _ _ h).elim
      | (simp only [Step.stuckOutcome] at h; injection h with ho; rw [← ho]; rfl)
      | (injection h with ho; subst ho; rfl)
      | (exfalso; simp_all; done)
      | split at h)


/-- A state is at a verified run-mode control point of code `c`. -/
def StackSafeAt (c : Code) (info : WFInfo) (σ : State) : Prop :=
  σ.mode = .run ∧
  ∃ f rest d instr nextPc,
    σ.frames = f :: rest ∧
    f.code = c ∧
    info.depthAt f.pc = some d ∧
    f.stack.size = d ∧
    WF.findInstr info.instrs f.pc = some (instr, nextPc)

/-- `reachable` states are the verified run-mode states whose current frame
is the verified code object at a point carrying a verified stack depth. -/
def reachable (c : Code) (info : WFInfo) (σ : State) : Prop :=
  StackSafeAt c info σ

/-- Single-step stack safety at a verified control point. -/
theorem wf_step_no_stackStuck {c : Code} {info : WFInfo}
    (hWF : WellFormed c info) {σ : State} (hσ : StackSafeAt c info σ) :
    ∀ o, Step.step σ = .finished o → isStackUnderflowOutcome o = false := by
  rcases hσ with ⟨hmode, f, rest, d, instr, nextPc, hframes, hcode, hdepth, hsize, hfind⟩
  rcases hWF with ⟨hscan, hd0, hlocalAll⟩
  have hloc := hlocalAll f.pc d hdepth
  rcases hloc with ⟨hle, instr', nextPc', hfind', edges, hlocCheck, hedges⟩
  have hfindEq : (instr', nextPc') = (instr, nextPc) := by
    have hh : some (instr', nextPc') = some (instr, nextPc) := by
      rw [← hfind']; exact hfind
    exact Option.some.inj hh
  have hok : InstrStackOK d instr' := localCheck_stackOK hlocCheck
  have hok' : InstrStackOK f.stack.size instr' := by
    rw [hsize]; exact hok
  have hdec := WF.decodeAt_of_findInstr hscan hfind'
  intro o hstep
  let f1 : Frame := { f with pc := nextPc' }
  have hok1 : InstrStackOK f1.stack.size instr' := by
    simpa [f1] using hok'
  have hstep' : Step.execInstr
      { σ with frames := f1 :: rest }
      f.pc f1 instr' = .finished o := by
    have hst : Step.step σ = Step.execInstr
        { σ with frames := f1 :: rest }
        f.pc f1 instr' := by
      unfold Step.step
      rw [hmode]
      simp only [hframes, hcode, hdec, f1]
    rwa [← hst]
  exact execInstr_safe _ _ f1 instr' hok1 o hstep' 

def stackStuckStep (σ : State) : Prop :=
  ∃ o, Step.step σ = .finished o ∧ isStackUnderflowOutcome o = true

theorem wf_no_stack_stuck {c : Code} {info : WFInfo}
    (hWF : WellFormed c info) {σ : State} (hσ : reachable c info σ) :
    ¬ stackStuckStep σ := by
  intro h
  rcases h with ⟨o, hstep, hstuck⟩
  have hsafe := wf_step_no_stackStuck hWF hσ o hstep
  rw [hsafe] at hstuck
  cases hstuck

end LeanElc
