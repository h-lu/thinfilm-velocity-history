module

public import Solution.Sector.Exponent

/-! Resolvents from the bounded elliptic inverse. At step ε the bounded
generator is (B⁻¹ + εI)⁻¹. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector

def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem inverse_pair (f : X) :
    inner ℂ (inverseX f) f = inner ℂ (weakInverse f) (formOp (weakInverse f)) := by
  rw [formOp_weakInverse,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem inverse_coercive (f : X) :
    ‖weakInverse f‖^2 ≤ (inner ℂ (inverseX f) f).re := by
  rw [inverse_pair]
  exact formOp_coercive _

theorem inverse_pos (f : X) : 0 ≤ (inner ℂ (inverseX f) f).re :=
  (sq_nonneg _).trans (inverse_coercive f)

theorem self_re (f : X) : (inner ℂ f f).re = ‖f‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

def shift (n : ℕ) : Op := inverseX + (step n : ℂ) • (1 : Op)
theorem shift_apply (n : ℕ) (x : X) : shift n x = inverseX x + (step n : ℂ) • x := rfl

theorem shift_lower (n : ℕ) : LowerReal (step n) (shift n) := by
  intro x
  rw [← inner_conj_symm,Complex.conj_re,shift_apply,inner_add_left,inner_smul_left,
    Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,self_re]
  exact le_add_of_nonneg_left (inverse_pos x)

def A (n : ℕ) : Op :=
  ((shift_lower n).equiv (step_pos n)).symm.toContinuousLinearMap

@[simp] theorem shift_A (n : ℕ) : shift n * A n = 1 :=
  ContinuousLinearMap.ext fun x => (shift_lower n).solve (step_pos n) x

@[simp] theorem A_shift (n : ℕ) : A n * shift n = 1 :=
  ContinuousLinearMap.ext fun x => ((shift_lower n).equiv (step_pos n)).symm_apply_apply x

theorem commute_A {Y : Op} (h : Commute Y inverseX) (n : ℕ) : Commute Y (A n) := by
  have he : Commute Y (shift n) :=
    h.add_right ((Commute.one_right Y).smul_right (step n : ℂ))
  calc
    Y * A n = A n * shift n * (Y * A n) := by rw [A_shift,one_mul]
    _ = A n * Y := by rw [mul_assoc,← mul_assoc (shift n),← he.eq,mul_assoc Y,shift_A,mul_one]

theorem inv_comm (n : ℕ) : Commute inverseX (A n) := commute_A (Commute.refl _) n
theorem A_comm (n m : ℕ) : Commute (A n) (A m) := commute_A (inv_comm n).symm m

def Rn (n : ℕ) : Op := inverseX * A n
theorem Rn_eq (n : ℕ) : Rn n = 1 - (step n : ℂ) • A n := by
  have he := shift_A n
  rw [shift,add_mul,smul_mul_assoc,one_mul] at he
  exact eq_sub_of_add_eq he

theorem split (n : ℕ) (x : X) : inverseX (A n x) + (step n : ℂ) • A n x = x :=
  (shift_lower n).solve (step_pos n) _

theorem Rn_contract (n : ℕ) : ‖Rn n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hx : ‖Rn n x‖^2 ≤ (inner ℂ (Rn n x) x).re := by
    conv_rhs => rhs; rhs; rw [← split n x]
    rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
    exact (self_re _).symm.trans_le (le_add_of_nonneg_right
      (mul_nonneg (step_pos n).le (inverse_pos _)))
  rcases (norm_nonneg (Rn n x)).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← sq]
  exact hx.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

end ThinFilm.Sector
