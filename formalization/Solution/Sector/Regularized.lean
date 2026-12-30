module

public import Solution.Sector.Angle

/-! Operator-norm control after application of the square of B⁻¹. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
variable {z : ℂ} {n m : ℕ}

def approx (n : ℕ) (z : ℂ) : Op := NormedSpace.exp (z • (-A n))

theorem approx_contract (hz : z ∈ Ω) (n : ℕ) : ‖approx n z‖ ≤ 1 := by
  rw [approx,smul_neg]
  exact exp_contract (accretive hz n)

theorem approx_add (n : ℕ) (z w : ℂ) : approx n (z+w) = approx n z * approx n w := by
  let : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold approx
  rw [add_smul z w (-A n)]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (-A n)).smul_left z).smul_right w)

theorem approx_comm (n : ℕ) (z : ℂ) : Commute inverseX (approx n z) :=
  ((inv_comm n).neg_right.smul_right z).exp_right

theorem approx_has (n : ℕ) (z : ℂ) :
    HasDerivAt (approx n) (approx n z * (-A n)) z := hasDerivAt_exp_smul_const (-A n) z

theorem approx_diff (n : ℕ) : Differentiable ℂ (approx n) :=
  fun z => (approx_has n z).differentiableAt

theorem step_error (n : ℕ) : ‖Rn n * inverseX - inverseX‖ ≤ step n := by
  have he : Rn n * inverseX - inverseX = -((step n : ℂ) • Rn n) := by
    rw [show Rn n * inverseX = (1 - (step n : ℂ) • A n) * inverseX by rw [← Rn_eq],
      sub_mul,one_mul,smul_mul_assoc,← (inv_comm _).eq]
    change inverseX - (step n : ℂ) • Rn n - inverseX = _
    abel
  rw [he,norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (step_pos n)]
  exact mul_le_of_le_one_right (step_pos _).le (Rn_contract _)

theorem pair_error (n m : ℕ) :
    ‖(A n - A m) * inverseX * inverseX‖ ≤ step n + step m := by
  rw [sub_mul,← (inv_comm n).eq,← (inv_comm m).eq,sub_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ inverseX _).trans
    (add_le_add (step_error _) ((norm_sub_rev _ _).trans_le (step_error _)))

def core (n : ℕ) (z : ℂ) : Op := approx n z * inverseX * inverseX

theorem core_error (hz : z ∈ Ω) (n m : ℕ) :
    ‖core n z - core m z‖ ≤ ‖z‖ * (step n + step m) := by
  have hA := accretive hz n
  have hB := accretive hz m
  apply ContinuousLinearMap.opNorm_le_bound _ (by have := step_pos n; have := step_pos m; positivity)
  intro x
  have h := exp_difference hA hB (((A_comm n m).smul_left z).smul_right z)
    (inverseX (inverseX x))
  rw [← smul_sub,smul_apply,norm_smul] at h
  simp only [core,sub_apply,mul_apply_eq_comp,approx,smul_neg]
  apply h.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((A n - A m) * inverseX * inverseX).le_of_opNorm_le (pair_error n m) x) (norm_nonneg _)

theorem core_has (n : ℕ) (z : ℂ) :
    HasDerivAt (core n) (-(approx n z * (Rn n * inverseX))) z := by
  apply (((approx_has n z).mul_const inverseX).mul_const inverseX).congr_deriv
  rw [mul_neg (approx n z) (A n),neg_mul,neg_mul,mul_assoc (approx n z) (A n),← (inv_comm n).eq,mul_assoc]
  rfl

theorem core_d (n : ℕ) : deriv (core n) = fun z => -(approx n z * (Rn n * inverseX)) :=
  funext fun z => (core_has n z).deriv

theorem core_d_has (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (core n)) (approx n z * Rn n * Rn n) z := by
  have he : A n * (Rn n * inverseX) = Rn n * Rn n := by
    rw [← mul_assoc,show A n * Rn n = Rn n * A n by
      rw [Rn,← mul_assoc,← (inv_comm n).eq],mul_assoc,← (inv_comm n).eq]
    rfl
  rw [core_d]
  apply ((approx_has n z).mul_const (Rn n * inverseX)).neg.congr_deriv
  rw [mul_neg (approx n z) (A n),neg_mul,neg_neg,mul_assoc,he,mul_assoc]

end ThinFilm.Sector
