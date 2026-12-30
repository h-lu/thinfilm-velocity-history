module

public import Solution.Sector.Resolvent

/-! Uniform contractivity on a complex sector from the numerical range of
the form. Neither self-adjointness nor a spectral expansion is used. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open Metric

def width := ‖formOp‖ + 1
def Ω := {z : ℂ | |z.im| * width < z.re}
theorem width_pos : 0 < width := by unfold width; positivity
theorem width_ge : 1 ≤ width := le_add_of_nonneg_left (norm_nonneg formOp)
theorem opened : IsOpen Ω := isOpen_lt (Complex.continuous_im.abs.mul continuous_const)
  Complex.continuous_re
theorem sector_eq : {z : ℂ | |z.im| < (width⁻¹) * z.re} = Ω := by
  ext z
  exact (lt_inv_mul_iff₀ width_pos).trans (by rw [mul_comm]; rfl)

theorem real_mem {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ Ω := by
  simp [Ω,ht]

variable {z : ℂ}

theorem re_pos (hz : z ∈ Ω) : 0 < z.re :=
  lt_of_le_of_lt (mul_nonneg (abs_nonneg _) width_pos.le) hz

theorem inv_norm (f : X) :
    ‖inner ℂ (inverseX f) f‖ ≤ width * (inner ℂ (inverseX f) f).re := by
  calc
    _ ≤ ‖weakInverse f‖ * ‖formOp (weakInverse f)‖ := by
      rw [inverse_pair]; exact norm_inner_le_norm (𝕜 := ℂ) (weakInverse f) (formOp (weakInverse f))
    _ ≤ ‖weakInverse f‖ * (‖formOp‖ * ‖weakInverse f‖) :=
      mul_le_mul_of_nonneg_left (formOp.le_opNorm _) (norm_nonneg _)
    _ = ‖formOp‖ * ‖weakInverse f‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (inverse_coercive f) (sq_nonneg _) width_pos.le

theorem rotated (hz : z ∈ Ω) (f : X) :
    0 ≤ (z * inner ℂ (inverseX f) f).re := by
  rw [Complex.mul_re,sub_nonneg]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm _).trans (inv_norm f)) (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hz) (inverse_pos f)

theorem accretive (hz : z ∈ Ω) (n : ℕ) : LowerReal 0 (z • A n) := by
  intro x
  rw [zero_mul,smul_apply,inner_smul_right]
  have he : inner ℂ x (A n x) =
      inner ℂ (inverseX (A n x)) (A n x) + (step n : ℂ) * inner ℂ (A n x) (A n x) := by
    conv_lhs => lhs; rw [← split n x]
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal]
  rw [he,mul_add,Complex.add_re]
  refine add_nonneg (rotated hz _) ?_
  have hi : inner ℂ (A n x) (A n x) = (↑(‖A n x‖ ^ 2) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  rw [hi,← Complex.ofReal_mul,Complex.re_mul_ofReal]
  exact mul_nonneg (re_pos hz).le (mul_nonneg (step_pos n).le (sq_nonneg _))

def rad := 1 / (3*width)
theorem rad_pos : 0 < rad := by unfold rad; have := width_pos; positivity

theorem real_ball {t : ℝ} (ht : 0 < t) :
    closedBall (t : ℂ) (rad*t) ⊆ Ω := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have him := (Complex.abs_im_le_norm _).trans hz
  have hre := (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hr : rad*t*width = t/3 := by unfold rad; have := width_pos; field_simp
  have hl := le_mul_of_one_le_right (mul_nonneg rad_pos.le ht.le) width_ge
  change |z.im| * width < z.re
  linarith [mul_le_mul_of_nonneg_right him width_pos.le,(abs_le.mp hre).1]

end ThinFilm.Sector
