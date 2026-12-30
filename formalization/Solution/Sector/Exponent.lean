module

public import Solution.External.BoundedSemigroup
public import Solution.Domain.Algebra

/-! Apply the real bounded semigroup estimate to the underlying real
Hilbert space for each fixed complex direction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open OAI.RegularPointCoordinates

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance realSpace : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

def forget : (H →L[ℂ] H) →+* (H →L[ℝ] H) where
  toFun := ContinuousLinearMap.restrictScalars ℝ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem forget_exp (A : H →L[ℂ] H) : forget (NormedSpace.exp (-A)) = expNeg (forget A) 1 := by
  let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (forget (H := H)) := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).continuous
  rw [NormedSpace.map_exp _ hc,map_neg,expNeg,one_smul]

omit [CompleteSpace H] in
theorem forget_pos {A : H →L[ℂ] H} (hA : LowerReal 0 A) (x : H) :
    0 ≤ inner ℝ x (forget A x) :=
  (zero_mul _).symm.trans_le (hA x)

theorem exp_contract {A : H →L[ℂ] H} (hA : LowerReal 0 A) : ‖NormedSpace.exp (-A)‖ ≤ 1 := by
  have h := expNeg_norm_le (forget A) (forget_pos hA) 1 zero_le_one
  rw [← forget_exp] at h
  exact (ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) _).symm.trans_le h

theorem exp_difference {A B : H →L[ℂ] H} (hA : LowerReal 0 A) (hB : LowerReal 0 B)
    (hab : Commute A B) (x : H) :
    ‖NormedSpace.exp (-A) x - NormedSpace.exp (-B) x‖ ≤ ‖(A-B) x‖ := by
  have h := expNeg_difference_bound (forget_pos hA) (forget_pos hB)
    (hab.map forget) 1 zero_le_one x
  rw [← forget_exp,← forget_exp,one_mul] at h
  exact h

end

abbrev Op := X →L[ℂ] X

theorem op_norm_one : ‖(1 : Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
theorem op_eval (A B : Op) (x : X) : (A*B) x = A (B x) := rfl

end ThinFilm.Sector
