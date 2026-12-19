import LeanElc.Lift.SymExec

namespace LeanElc.Examples.Auto

open LeanElc

def bytesOf (xs : List Nat) : ByteArray :=
  ByteArray.mk (xs.map UInt8.ofNat).toArray

/-- Compiled bytecode of `auto-arith`. -/
def auto_arithCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 95, 2, 2, 90, 92, 135]
  , consts := #[]
  , maxdepth := 5 }

@[simp] theorem auto_arith_dec0 : auto_arithCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_arith_dec1 : auto_arithCode.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_arith_dec2 : auto_arithCode.decodeAt 2 = .ok (.mult, 3) := rfl
@[simp] theorem auto_arith_dec3 : auto_arithCode.decodeAt 3 = .ok (.stackRef 2, 4) := rfl
@[simp] theorem auto_arith_dec4 : auto_arithCode.decodeAt 4 = .ok (.stackRef 2, 5) := rfl
@[simp] theorem auto_arith_dec5 : auto_arithCode.decodeAt 5 = .ok (.diff, 6) := rfl
@[simp] theorem auto_arith_dec6 : auto_arithCode.decodeAt 6 = .ok (.plus, 7) := rfl
@[simp] theorem auto_arith_dec7 : auto_arithCode.decodeAt 7 = .ok (.ret, 8) := rfl
@[simp] theorem auto_arith_args : auto_arithCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_arithExp : FExp := FExp.int (IExp.add (IExp.mul (IExp.arg 0) (IExp.arg 1)) (IExp.sub (IExp.arg 0) (IExp.arg 1)))
def auto_arithLift (a b : Int) : LResult Val :=
  liftStraight auto_arithCode 20 [a, b]

theorem auto_arith_sym (a b : Int) :
    symExecStraight auto_arithCode 20 0 (initSymStack [a, b]) = some auto_arithExp := by
  simp [symExecStraight, symStep, auto_arithExp]

theorem auto_arith_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_arithCode [.int a, .int b] σ (.ok (.int (auto_arithExp.eval [a, b]))) := by
  have hsym := auto_arith_sym a b
  exact symExecStraight_lift_ok σ auto_arithCode [a, b] 20 auto_arithExp (by simp [auto_arith_args]) hD hsym

theorem auto_arith_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_arithLift a b = .ok (.int (auto_arithExp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_arithCode [a, b] 20 auto_arithExp (by simp [auto_arith_args]) hD (auto_arith_sym a b)

/-- Compiled bytecode of `auto-mix`. -/
def auto_mixCode : Code :=
  { args := ArgDesc.ofBits 771
  , bytes := bytesOf [2, 2, 92, 3, 2, 95, 3, 90, 93, 135]
  , consts := #[]
  , maxdepth := 6 }

@[simp] theorem auto_mix_dec0 : auto_mixCode.decodeAt 0 = .ok (.stackRef 2, 1) := rfl
@[simp] theorem auto_mix_dec1 : auto_mixCode.decodeAt 1 = .ok (.stackRef 2, 2) := rfl
@[simp] theorem auto_mix_dec2 : auto_mixCode.decodeAt 2 = .ok (.plus, 3) := rfl
@[simp] theorem auto_mix_dec3 : auto_mixCode.decodeAt 3 = .ok (.stackRef 3, 4) := rfl
@[simp] theorem auto_mix_dec4 : auto_mixCode.decodeAt 4 = .ok (.stackRef 2, 5) := rfl
@[simp] theorem auto_mix_dec5 : auto_mixCode.decodeAt 5 = .ok (.mult, 6) := rfl
@[simp] theorem auto_mix_dec6 : auto_mixCode.decodeAt 6 = .ok (.stackRef 3, 7) := rfl
@[simp] theorem auto_mix_dec7 : auto_mixCode.decodeAt 7 = .ok (.diff, 8) := rfl
@[simp] theorem auto_mix_dec8 : auto_mixCode.decodeAt 8 = .ok (.max, 9) := rfl
@[simp] theorem auto_mix_dec9 : auto_mixCode.decodeAt 9 = .ok (.ret, 10) := rfl
@[simp] theorem auto_mix_args : auto_mixCode.args = { mandatory := 3, rest := false, nonrest := 3 } := rfl
def auto_mixExp : FExp := FExp.int (IExp.max (IExp.add (IExp.arg 0) (IExp.arg 1)) (IExp.sub (IExp.mul (IExp.arg 0) (IExp.arg 2)) (IExp.arg 1)))
def auto_mixLift (a b c : Int) : LResult Val :=
  liftStraight auto_mixCode 20 [a, b, c]

theorem auto_mix_sym (a b c : Int) :
    symExecStraight auto_mixCode 20 0 (initSymStack [a, b, c]) = some auto_mixExp := by
  simp [symExecStraight, symStep, auto_mixExp]

theorem auto_mix_lift_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_mixCode [.int a, .int b, .int c] σ (.ok (.int (auto_mixExp.eval [a, b, c]))) := by
  have hsym := auto_mix_sym a b c
  exact symExecStraight_lift_ok σ auto_mixCode [a, b, c] 20 auto_mixExp (by simp [auto_mix_args]) hD hsym

theorem auto_mix_liftStraight_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_mixLift a b c = .ok (.int (auto_mixExp.eval [a, b, c])) := by
  exact liftStraight_lift_ok σ auto_mixCode [a, b, c] 20 auto_mixExp (by simp [auto_mix_args]) hD (auto_mix_sym a b c)

/-- Compiled bytecode of `auto-nested`. -/
def auto_nestedCode : Code :=
  { args := ArgDesc.ofBits 771
  , bytes := bytesOf [2, 2, 2, 93, 92, 3, 3, 94, 2, 90, 95, 135]
  , consts := #[]
  , maxdepth := 6 }

@[simp] theorem auto_nested_dec0 : auto_nestedCode.decodeAt 0 = .ok (.stackRef 2, 1) := rfl
@[simp] theorem auto_nested_dec1 : auto_nestedCode.decodeAt 1 = .ok (.stackRef 2, 2) := rfl
@[simp] theorem auto_nested_dec2 : auto_nestedCode.decodeAt 2 = .ok (.stackRef 2, 3) := rfl
@[simp] theorem auto_nested_dec3 : auto_nestedCode.decodeAt 3 = .ok (.max, 4) := rfl
@[simp] theorem auto_nested_dec4 : auto_nestedCode.decodeAt 4 = .ok (.plus, 5) := rfl
@[simp] theorem auto_nested_dec5 : auto_nestedCode.decodeAt 5 = .ok (.stackRef 3, 6) := rfl
@[simp] theorem auto_nested_dec6 : auto_nestedCode.decodeAt 6 = .ok (.stackRef 3, 7) := rfl
@[simp] theorem auto_nested_dec7 : auto_nestedCode.decodeAt 7 = .ok (.min, 8) := rfl
@[simp] theorem auto_nested_dec8 : auto_nestedCode.decodeAt 8 = .ok (.stackRef 2, 9) := rfl
@[simp] theorem auto_nested_dec9 : auto_nestedCode.decodeAt 9 = .ok (.diff, 10) := rfl
@[simp] theorem auto_nested_dec10 : auto_nestedCode.decodeAt 10 = .ok (.mult, 11) := rfl
@[simp] theorem auto_nested_dec11 : auto_nestedCode.decodeAt 11 = .ok (.ret, 12) := rfl
@[simp] theorem auto_nested_args : auto_nestedCode.args = { mandatory := 3, rest := false, nonrest := 3 } := rfl
def auto_nestedExp : FExp := FExp.int (IExp.mul (IExp.add (IExp.arg 0) (IExp.max (IExp.arg 1) (IExp.arg 2))) (IExp.sub (IExp.min (IExp.arg 0) (IExp.arg 1)) (IExp.arg 2)))
def auto_nestedLift (a b c : Int) : LResult Val :=
  liftStraight auto_nestedCode 20 [a, b, c]

theorem auto_nested_sym (a b c : Int) :
    symExecStraight auto_nestedCode 20 0 (initSymStack [a, b, c]) = some auto_nestedExp := by
  simp [symExecStraight, symStep, auto_nestedExp]

theorem auto_nested_lift_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_nestedCode [.int a, .int b, .int c] σ (.ok (.int (auto_nestedExp.eval [a, b, c]))) := by
  have hsym := auto_nested_sym a b c
  exact symExecStraight_lift_ok σ auto_nestedCode [a, b, c] 20 auto_nestedExp (by simp [auto_nested_args]) hD hsym

theorem auto_nested_liftStraight_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_nestedLift a b c = .ok (.int (auto_nestedExp.eval [a, b, c])) := by
  exact liftStraight_lift_ok σ auto_nestedCode [a, b, c] 20 auto_nestedExp (by simp [auto_nested_args]) hD (auto_nested_sym a b c)

/-- Compiled bytecode of `auto-const`. -/
def auto_constCode : Code :=
  { args := ArgDesc.ofBits 257
  , bytes := bytesOf [137, 192, 92, 135]
  , consts := #[Val.int (10)]
  , maxdepth := 3 }

@[simp] theorem auto_const_dec0 : auto_constCode.decodeAt 0 = .ok (.dup, 1) := rfl
@[simp] theorem auto_const_dec1 : auto_constCode.decodeAt 1 = .ok (.constant 0, 2) := rfl
@[simp] theorem auto_const_dec2 : auto_constCode.decodeAt 2 = .ok (.plus, 3) := rfl
@[simp] theorem auto_const_dec3 : auto_constCode.decodeAt 3 = .ok (.ret, 4) := rfl
@[simp] theorem auto_const_const0 : auto_constCode.consts[0]? = some (.int 10) := rfl
@[simp] theorem auto_const_args : auto_constCode.args = { mandatory := 1, rest := false, nonrest := 1 } := rfl
def auto_constExp : FExp := FExp.int (IExp.add (IExp.arg 0) (IExp.cst 10))
def auto_constLift (a : Int) : LResult Val :=
  liftStraight auto_constCode 20 [a]

theorem auto_const_sym (a : Int) :
    symExecStraight auto_constCode 20 0 (initSymStack [a]) = some auto_constExp := by
  simp [symExecStraight, symStep, auto_constExp]

theorem auto_const_lift_ok (σ : State) (a : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_constCode [.int a] σ (.ok (.int (auto_constExp.eval [a]))) := by
  have hsym := auto_const_sym a
  exact symExecStraight_lift_ok σ auto_constCode [a] 20 auto_constExp (by simp [auto_const_args]) hD hsym

theorem auto_const_liftStraight_ok (σ : State) (a : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_constLift a = .ok (.int (auto_constExp.eval [a])) := by
  exact liftStraight_lift_ok σ auto_constCode [a] 20 auto_constExp (by simp [auto_const_args]) hD (auto_const_sym a)

/-- Compiled bytecode of `auto-const2`. -/
def auto_const2Code : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 192, 95, 135]
  , consts := #[Val.int (100)]
  , maxdepth := 4 }

@[simp] theorem auto_const2_dec0 : auto_const2Code.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_const2_dec1 : auto_const2Code.decodeAt 1 = .ok (.constant 0, 2) := rfl
@[simp] theorem auto_const2_dec2 : auto_const2Code.decodeAt 2 = .ok (.mult, 3) := rfl
@[simp] theorem auto_const2_dec3 : auto_const2Code.decodeAt 3 = .ok (.ret, 4) := rfl
@[simp] theorem auto_const2_const0 : auto_const2Code.consts[0]? = some (.int 100) := rfl
@[simp] theorem auto_const2_args : auto_const2Code.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_const2Exp : FExp := FExp.int (IExp.mul (IExp.arg 0) (IExp.cst 100))
def auto_const2Lift (a b : Int) : LResult Val :=
  liftStraight auto_const2Code 20 [a, b]

theorem auto_const2_sym (a b : Int) :
    symExecStraight auto_const2Code 20 0 (initSymStack [a, b]) = some auto_const2Exp := by
  simp [symExecStraight, symStep, auto_const2Exp]

theorem auto_const2_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_const2Code [.int a, .int b] σ (.ok (.int (auto_const2Exp.eval [a, b]))) := by
  have hsym := auto_const2_sym a b
  exact symExecStraight_lift_ok σ auto_const2Code [a, b] 20 auto_const2Exp (by simp [auto_const2_args]) hD hsym

theorem auto_const2_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_const2Lift a b = .ok (.int (auto_const2Exp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_const2Code [a, b] 20 auto_const2Exp (by simp [auto_const2_args]) hD (auto_const2_sym a b)

/-- Compiled bytecode of `auto-stackset`. -/
def auto_stacksetCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 137, 2, 92, 178, 1, 137, 1, 95, 135]
  , consts := #[]
  , maxdepth := 5 }

@[simp] theorem auto_stackset_dec0 : auto_stacksetCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_stackset_dec1 : auto_stacksetCode.decodeAt 1 = .ok (.dup, 2) := rfl
@[simp] theorem auto_stackset_dec2 : auto_stacksetCode.decodeAt 2 = .ok (.stackRef 2, 3) := rfl
@[simp] theorem auto_stackset_dec3 : auto_stacksetCode.decodeAt 3 = .ok (.plus, 4) := rfl
@[simp] theorem auto_stackset_dec4 : auto_stacksetCode.decodeAt 4 = .ok (.stackSet 1, 6) := rfl
@[simp] theorem auto_stackset_dec6 : auto_stacksetCode.decodeAt 6 = .ok (.dup, 7) := rfl
@[simp] theorem auto_stackset_dec7 : auto_stacksetCode.decodeAt 7 = .ok (.stackRef 1, 8) := rfl
@[simp] theorem auto_stackset_dec8 : auto_stacksetCode.decodeAt 8 = .ok (.mult, 9) := rfl
@[simp] theorem auto_stackset_dec9 : auto_stacksetCode.decodeAt 9 = .ok (.ret, 10) := rfl
@[simp] theorem auto_stackset_args : auto_stacksetCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_stacksetExp : FExp := FExp.int (IExp.mul (IExp.add (IExp.arg 0) (IExp.arg 1)) (IExp.add (IExp.arg 0) (IExp.arg 1)))
def auto_stacksetLift (a b : Int) : LResult Val :=
  liftStraight auto_stacksetCode 20 [a, b]

theorem auto_stackset_sym (a b : Int) :
    symExecStraight auto_stacksetCode 20 0 (initSymStack [a, b]) = some auto_stacksetExp := by
  simp [symExecStraight, symStep, auto_stacksetExp]

theorem auto_stackset_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_stacksetCode [.int a, .int b] σ (.ok (.int (auto_stacksetExp.eval [a, b]))) := by
  have hsym := auto_stackset_sym a b
  exact symExecStraight_lift_ok σ auto_stacksetCode [a, b] 20 auto_stacksetExp (by simp [auto_stackset_args]) hD hsym

theorem auto_stackset_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_stacksetLift a b = .ok (.int (auto_stacksetExp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_stacksetCode [a, b] 20 auto_stacksetExp (by simp [auto_stackset_args]) hD (auto_stackset_sym a b)

/-- Compiled bytecode of `auto-compare`. -/
def auto_compareCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 87, 131, 9, 0, 1, 84, 135, 83, 135]
  , consts := #[]
  , maxdepth := 4 }

@[simp] theorem auto_compare_dec0 : auto_compareCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_compare_dec1 : auto_compareCode.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_compare_dec2 : auto_compareCode.decodeAt 2 = .ok (.lss, 3) := rfl
@[simp] theorem auto_compare_dec3 : auto_compareCode.decodeAt 3 = .ok (.gotoIfNil 9, 6) := rfl
@[simp] theorem auto_compare_dec6 : auto_compareCode.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem auto_compare_dec7 : auto_compareCode.decodeAt 7 = .ok (.add1, 8) := rfl
@[simp] theorem auto_compare_dec8 : auto_compareCode.decodeAt 8 = .ok (.ret, 9) := rfl
@[simp] theorem auto_compare_dec9 : auto_compareCode.decodeAt 9 = .ok (.sub1, 10) := rfl
@[simp] theorem auto_compare_dec10 : auto_compareCode.decodeAt 10 = .ok (.ret, 11) := rfl
@[simp] theorem auto_compare_args : auto_compareCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_compareExp : FExp := FExp.ite (BExp.not (BExp.lt (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.sub1 (IExp.arg 1))) (FExp.int (IExp.add1 (IExp.arg 0)))
def auto_compareLift (a b : Int) : LResult Val :=
  liftStraight auto_compareCode 20 [a, b]

theorem auto_compare_sym (a b : Int) :
    symExecStraight auto_compareCode 20 0 (initSymStack [a, b]) = some auto_compareExp := by
  simp [symExecStraight, symStep, mergeCond, auto_compareExp]

theorem auto_compare_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_compareCode [.int a, .int b] σ (.ok (.int (auto_compareExp.eval [a, b]))) := by
  have hsym := auto_compare_sym a b
  exact symExecStraight_lift_ok σ auto_compareCode [a, b] 20 auto_compareExp (by simp [auto_compare_args]) hD hsym

theorem auto_compare_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_compareLift a b = .ok (.int (auto_compareExp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_compareCode [a, b] 20 auto_compareExp (by simp [auto_compare_args]) hD (auto_compare_sym a b)

/-- Compiled bytecode of `auto-compare2`. -/
def auto_compare2Code : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 89, 131, 10, 0, 1, 192, 95, 135, 137, 192, 95, 135]
  , consts := #[Val.int (2)]
  , maxdepth := 4 }

@[simp] theorem auto_compare2_dec0 : auto_compare2Code.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_compare2_dec1 : auto_compare2Code.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_compare2_dec2 : auto_compare2Code.decodeAt 2 = .ok (.geq, 3) := rfl
@[simp] theorem auto_compare2_dec3 : auto_compare2Code.decodeAt 3 = .ok (.gotoIfNil 10, 6) := rfl
@[simp] theorem auto_compare2_dec6 : auto_compare2Code.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem auto_compare2_dec7 : auto_compare2Code.decodeAt 7 = .ok (.constant 0, 8) := rfl
@[simp] theorem auto_compare2_dec8 : auto_compare2Code.decodeAt 8 = .ok (.mult, 9) := rfl
@[simp] theorem auto_compare2_dec9 : auto_compare2Code.decodeAt 9 = .ok (.ret, 10) := rfl
@[simp] theorem auto_compare2_dec10 : auto_compare2Code.decodeAt 10 = .ok (.dup, 11) := rfl
@[simp] theorem auto_compare2_dec11 : auto_compare2Code.decodeAt 11 = .ok (.constant 0, 12) := rfl
@[simp] theorem auto_compare2_dec12 : auto_compare2Code.decodeAt 12 = .ok (.mult, 13) := rfl
@[simp] theorem auto_compare2_dec13 : auto_compare2Code.decodeAt 13 = .ok (.ret, 14) := rfl
@[simp] theorem auto_compare2_const0 : auto_compare2Code.consts[0]? = some (.int 2) := rfl
@[simp] theorem auto_compare2_args : auto_compare2Code.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_compare2Exp : FExp := FExp.ite (BExp.not (BExp.ge (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.mul (IExp.arg 1) (IExp.cst 2))) (FExp.int (IExp.mul (IExp.arg 0) (IExp.cst 2)))
def auto_compare2Lift (a b : Int) : LResult Val :=
  liftStraight auto_compare2Code 20 [a, b]

theorem auto_compare2_sym (a b : Int) :
    symExecStraight auto_compare2Code 20 0 (initSymStack [a, b]) = some auto_compare2Exp := by
  simp [symExecStraight, symStep, mergeCond, auto_compare2Exp]

theorem auto_compare2_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_compare2Code [.int a, .int b] σ (.ok (.int (auto_compare2Exp.eval [a, b]))) := by
  have hsym := auto_compare2_sym a b
  exact symExecStraight_lift_ok σ auto_compare2Code [a, b] 20 auto_compare2Exp (by simp [auto_compare2_args]) hD hsym

theorem auto_compare2_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_compare2Lift a b = .ok (.int (auto_compare2Exp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_compare2Code [a, b] 20 auto_compare2Exp (by simp [auto_compare2_args]) hD (auto_compare2_sym a b)

/-- Compiled bytecode of `auto-compare3`. -/
def auto_compare3Code : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 88, 131, 10, 0, 1, 192, 92, 135, 137, 193, 95, 135]
  , consts := #[Val.int (10), Val.int (3)]
  , maxdepth := 4 }

@[simp] theorem auto_compare3_dec0 : auto_compare3Code.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_compare3_dec1 : auto_compare3Code.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_compare3_dec2 : auto_compare3Code.decodeAt 2 = .ok (.leq, 3) := rfl
@[simp] theorem auto_compare3_dec3 : auto_compare3Code.decodeAt 3 = .ok (.gotoIfNil 10, 6) := rfl
@[simp] theorem auto_compare3_dec6 : auto_compare3Code.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem auto_compare3_dec7 : auto_compare3Code.decodeAt 7 = .ok (.constant 0, 8) := rfl
@[simp] theorem auto_compare3_dec8 : auto_compare3Code.decodeAt 8 = .ok (.plus, 9) := rfl
@[simp] theorem auto_compare3_dec9 : auto_compare3Code.decodeAt 9 = .ok (.ret, 10) := rfl
@[simp] theorem auto_compare3_dec10 : auto_compare3Code.decodeAt 10 = .ok (.dup, 11) := rfl
@[simp] theorem auto_compare3_dec11 : auto_compare3Code.decodeAt 11 = .ok (.constant 1, 12) := rfl
@[simp] theorem auto_compare3_dec12 : auto_compare3Code.decodeAt 12 = .ok (.mult, 13) := rfl
@[simp] theorem auto_compare3_dec13 : auto_compare3Code.decodeAt 13 = .ok (.ret, 14) := rfl
@[simp] theorem auto_compare3_const0 : auto_compare3Code.consts[0]? = some (.int 10) := rfl
@[simp] theorem auto_compare3_const1 : auto_compare3Code.consts[1]? = some (.int 3) := rfl
@[simp] theorem auto_compare3_args : auto_compare3Code.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_compare3Exp : FExp := FExp.ite (BExp.not (BExp.le (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.mul (IExp.arg 1) (IExp.cst 3))) (FExp.int (IExp.add (IExp.arg 0) (IExp.cst 10)))
def auto_compare3Lift (a b : Int) : LResult Val :=
  liftStraight auto_compare3Code 20 [a, b]

theorem auto_compare3_sym (a b : Int) :
    symExecStraight auto_compare3Code 20 0 (initSymStack [a, b]) = some auto_compare3Exp := by
  simp [symExecStraight, symStep, mergeCond, auto_compare3Exp]

theorem auto_compare3_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_compare3Code [.int a, .int b] σ (.ok (.int (auto_compare3Exp.eval [a, b]))) := by
  have hsym := auto_compare3_sym a b
  exact symExecStraight_lift_ok σ auto_compare3Code [a, b] 20 auto_compare3Exp (by simp [auto_compare3_args]) hD hsym

theorem auto_compare3_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_compare3Lift a b = .ok (.int (auto_compare3Exp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_compare3Code [a, b] 20 auto_compare3Exp (by simp [auto_compare3_args]) hD (auto_compare3_sym a b)

/-- Compiled bytecode of `auto-or`. -/
def auto_orCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 87, 132, 12, 0, 1, 1, 86, 131, 16, 0, 1, 1, 92, 135, 1, 1, 90, 135]
  , consts := #[]
  , maxdepth := 4 }

@[simp] theorem auto_or_dec0 : auto_orCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_or_dec1 : auto_orCode.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_or_dec2 : auto_orCode.decodeAt 2 = .ok (.lss, 3) := rfl
@[simp] theorem auto_or_dec3 : auto_orCode.decodeAt 3 = .ok (.gotoIfNotNil 12, 6) := rfl
@[simp] theorem auto_or_dec6 : auto_orCode.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem auto_or_dec7 : auto_orCode.decodeAt 7 = .ok (.stackRef 1, 8) := rfl
@[simp] theorem auto_or_dec8 : auto_orCode.decodeAt 8 = .ok (.gtr, 9) := rfl
@[simp] theorem auto_or_dec9 : auto_orCode.decodeAt 9 = .ok (.gotoIfNil 16, 12) := rfl
@[simp] theorem auto_or_dec12 : auto_orCode.decodeAt 12 = .ok (.stackRef 1, 13) := rfl
@[simp] theorem auto_or_dec13 : auto_orCode.decodeAt 13 = .ok (.stackRef 1, 14) := rfl
@[simp] theorem auto_or_dec14 : auto_orCode.decodeAt 14 = .ok (.plus, 15) := rfl
@[simp] theorem auto_or_dec15 : auto_orCode.decodeAt 15 = .ok (.ret, 16) := rfl
@[simp] theorem auto_or_dec16 : auto_orCode.decodeAt 16 = .ok (.stackRef 1, 17) := rfl
@[simp] theorem auto_or_dec17 : auto_orCode.decodeAt 17 = .ok (.stackRef 1, 18) := rfl
@[simp] theorem auto_or_dec18 : auto_orCode.decodeAt 18 = .ok (.diff, 19) := rfl
@[simp] theorem auto_or_dec19 : auto_orCode.decodeAt 19 = .ok (.ret, 20) := rfl
@[simp] theorem auto_or_args : auto_orCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_orExp : FExp := FExp.ite (BExp.lt (IExp.arg 0) (IExp.arg 1)) (FExp.int (IExp.add (IExp.arg 0) (IExp.arg 1))) (FExp.ite (BExp.not (BExp.gt (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.sub (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.add (IExp.arg 0) (IExp.arg 1))))
def auto_orLift (a b : Int) : LResult Val :=
  liftStraight auto_orCode 20 [a, b]

theorem auto_or_sym (a b : Int) :
    symExecStraight auto_orCode 20 0 (initSymStack [a, b]) = some auto_orExp := by
  simp [symExecStraight, symStep, mergeCond, auto_orExp]

theorem auto_or_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_orCode [.int a, .int b] σ (.ok (.int (auto_orExp.eval [a, b]))) := by
  have hsym := auto_or_sym a b
  exact symExecStraight_lift_ok σ auto_orCode [a, b] 20 auto_orExp (by simp [auto_or_args]) hD hsym

theorem auto_or_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_orLift a b = .ok (.int (auto_orExp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_orCode [a, b] 20 auto_orExp (by simp [auto_or_args]) hD (auto_or_sym a b)

/-- Compiled bytecode of `auto-chain`. -/
def auto_chainCode : Code :=
  { args := ArgDesc.ofBits 514
  , bytes := bytesOf [1, 1, 85, 131, 8, 0, 1, 135, 1, 1, 86, 131, 18, 0, 1, 1, 90, 135, 1, 1, 92, 135]
  , consts := #[]
  , maxdepth := 4 }

@[simp] theorem auto_chain_dec0 : auto_chainCode.decodeAt 0 = .ok (.stackRef 1, 1) := rfl
@[simp] theorem auto_chain_dec1 : auto_chainCode.decodeAt 1 = .ok (.stackRef 1, 2) := rfl
@[simp] theorem auto_chain_dec2 : auto_chainCode.decodeAt 2 = .ok (.numEq, 3) := rfl
@[simp] theorem auto_chain_dec3 : auto_chainCode.decodeAt 3 = .ok (.gotoIfNil 8, 6) := rfl
@[simp] theorem auto_chain_dec6 : auto_chainCode.decodeAt 6 = .ok (.stackRef 1, 7) := rfl
@[simp] theorem auto_chain_dec7 : auto_chainCode.decodeAt 7 = .ok (.ret, 8) := rfl
@[simp] theorem auto_chain_dec8 : auto_chainCode.decodeAt 8 = .ok (.stackRef 1, 9) := rfl
@[simp] theorem auto_chain_dec9 : auto_chainCode.decodeAt 9 = .ok (.stackRef 1, 10) := rfl
@[simp] theorem auto_chain_dec10 : auto_chainCode.decodeAt 10 = .ok (.gtr, 11) := rfl
@[simp] theorem auto_chain_dec11 : auto_chainCode.decodeAt 11 = .ok (.gotoIfNil 18, 14) := rfl
@[simp] theorem auto_chain_dec14 : auto_chainCode.decodeAt 14 = .ok (.stackRef 1, 15) := rfl
@[simp] theorem auto_chain_dec15 : auto_chainCode.decodeAt 15 = .ok (.stackRef 1, 16) := rfl
@[simp] theorem auto_chain_dec16 : auto_chainCode.decodeAt 16 = .ok (.diff, 17) := rfl
@[simp] theorem auto_chain_dec17 : auto_chainCode.decodeAt 17 = .ok (.ret, 18) := rfl
@[simp] theorem auto_chain_dec18 : auto_chainCode.decodeAt 18 = .ok (.stackRef 1, 19) := rfl
@[simp] theorem auto_chain_dec19 : auto_chainCode.decodeAt 19 = .ok (.stackRef 1, 20) := rfl
@[simp] theorem auto_chain_dec20 : auto_chainCode.decodeAt 20 = .ok (.plus, 21) := rfl
@[simp] theorem auto_chain_dec21 : auto_chainCode.decodeAt 21 = .ok (.ret, 22) := rfl
@[simp] theorem auto_chain_args : auto_chainCode.args = { mandatory := 2, rest := false, nonrest := 2 } := rfl
def auto_chainExp : FExp := FExp.ite (BExp.not (BExp.numEq (IExp.arg 0) (IExp.arg 1))) (FExp.ite (BExp.not (BExp.gt (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.add (IExp.arg 0) (IExp.arg 1))) (FExp.int (IExp.sub (IExp.arg 0) (IExp.arg 1)))) (FExp.int (IExp.arg 0))
def auto_chainLift (a b : Int) : LResult Val :=
  liftStraight auto_chainCode 20 [a, b]

theorem auto_chain_sym (a b : Int) :
    symExecStraight auto_chainCode 20 0 (initSymStack [a, b]) = some auto_chainExp := by
  simp [symExecStraight, symStep, mergeCond, auto_chainExp]

theorem auto_chain_lift_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_chainCode [.int a, .int b] σ (.ok (.int (auto_chainExp.eval [a, b]))) := by
  have hsym := auto_chain_sym a b
  exact symExecStraight_lift_ok σ auto_chainCode [a, b] 20 auto_chainExp (by simp [auto_chain_args]) hD hsym

theorem auto_chain_liftStraight_ok (σ : State) (a b : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_chainLift a b = .ok (.int (auto_chainExp.eval [a, b])) := by
  exact liftStraight_lift_ok σ auto_chainCode [a, b] 20 auto_chainExp (by simp [auto_chain_args]) hD (auto_chain_sym a b)

end LeanElc.Examples.Auto
