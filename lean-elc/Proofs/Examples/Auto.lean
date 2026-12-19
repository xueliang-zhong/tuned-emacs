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
def auto_arithExp : IExp := IExp.add (IExp.mul (IExp.arg 0) (IExp.arg 1)) (IExp.sub (IExp.arg 0) (IExp.arg 1))
def auto_arithLift (a b : Int) : LResult Val :=
  liftStraight auto_arithCode 20 [a, b]

theorem auto_arith_sym (a b : Int) :
    symExecStraight auto_arithCode 20 0 (initSymStack [a, b]) = some auto_arithExp := by
  simp [symExecStraight, symStep, initSymStack, IExp.add, IExp.sub, IExp.mul, IExp.max, IExp.min]; rfl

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
def auto_mixExp : IExp := IExp.max (IExp.add (IExp.arg 0) (IExp.arg 1)) (IExp.sub (IExp.mul (IExp.arg 0) (IExp.arg 2)) (IExp.arg 1))
def auto_mixLift (a b c : Int) : LResult Val :=
  liftStraight auto_mixCode 20 [a, b, c]

theorem auto_mix_sym (a b c : Int) :
    symExecStraight auto_mixCode 20 0 (initSymStack [a, b, c]) = some auto_mixExp := by
  simp [symExecStraight, symStep, initSymStack, IExp.add, IExp.sub, IExp.mul, IExp.max, IExp.min]; rfl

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
def auto_nestedExp : IExp := IExp.mul (IExp.add (IExp.arg 0) (IExp.max (IExp.arg 1) (IExp.arg 2))) (IExp.sub (IExp.min (IExp.arg 0) (IExp.arg 1)) (IExp.arg 2))
def auto_nestedLift (a b c : Int) : LResult Val :=
  liftStraight auto_nestedCode 20 [a, b, c]

theorem auto_nested_sym (a b c : Int) :
    symExecStraight auto_nestedCode 20 0 (initSymStack [a, b, c]) = some auto_nestedExp := by
  simp [symExecStraight, symStep, initSymStack, IExp.add, IExp.sub, IExp.mul, IExp.max, IExp.min]; rfl

theorem auto_nested_lift_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    run_bc_rel auto_nestedCode [.int a, .int b, .int c] σ (.ok (.int (auto_nestedExp.eval [a, b, c]))) := by
  have hsym := auto_nested_sym a b c
  exact symExecStraight_lift_ok σ auto_nestedCode [a, b, c] 20 auto_nestedExp (by simp [auto_nested_args]) hD hsym

theorem auto_nested_liftStraight_ok (σ : State) (a b c : Int) (hD : σ.evalDepth + 1 ≤ defaultMaxEvalDepth) :
    auto_nestedLift a b c = .ok (.int (auto_nestedExp.eval [a, b, c])) := by
  exact liftStraight_lift_ok σ auto_nestedCode [a, b, c] 20 auto_nestedExp (by simp [auto_nested_args]) hD (auto_nested_sym a b c)

end LeanElc.Examples.Auto
