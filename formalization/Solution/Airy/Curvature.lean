module

public import Solution.Airy.Leading

/-! The smaller curvature term follows from the derivative of the difference
of squares in the Airy parametrization. This avoids subtracting equivalent
leading terms. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def modelC (t : ℝ) := scale * Bi t ^ 2 / √t

theorem modelC_top : Tendsto modelC atTop atTop := by
  have ha := a₁_pos
  have hs := scale_pos
  have h₀ := a₀_pos
  let m := √3 * a₁
  have hm : 0 < m := by dsimp [m]; positivity
  apply tendsto_atTop_mono' atTop _
    ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop).const_mul_atTop
      (mul_pos hs (pow_pos hm 2)))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hb : m * t ≤ Bi t := le_trans (le_add_of_nonneg_left (by positivity)) (bi_bound ht.le)
  have hr := Real.sqrt_pos.mpr ht
  change scale * m ^ 2 * (t * √t) ≤ scale * Bi t ^ 2 / √t
  rw [le_div_iff₀ hr, mul_assoc, mul_assoc t, ← pow_two (√t), Real.sq_sqrt ht.le]
  calc
    _ = scale * (m * t)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hm ht).le hb _) hs.le

theorem modelC_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt modelC ((2 * scale * Bi t ^ 2) * (normalized t - correction t)) t := by
  have hb := bi_pos ht.le
  have hr := Real.sqrt_pos.mpr ht
  refine ((((bi_deriv t).pow 2).const_mul scale).div
    (Real.hasDerivAt_sqrt ht.ne') hr.ne').congr_deriv ?_
  simp only [Pi.pow_apply, normalized, correction, Nat.cast_ofNat]
  field_simp
  ring

theorem curvature_ratio : Tendsto (fun t => -secondValue t / modelC t) atTop (𝓝 1) := by
  have hc := normalized_limit.sub correction_zero
  rw [sub_zero] at hc
  apply ratio_top (df := fun t => 2 * scale * Bi t ^ 2)
    (dg := fun t => (2 * scale * Bi t ^ 2) * (normalized t - correction t)) _ modelC_top
  · have hi := hc.inv₀ one_ne_zero
    rw [inv_one] at hi
    apply hi.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h : 0 < 2 * scale * Bi t ^ 2 :=
      mul_pos (mul_pos two_pos scale_pos) (pow_pos (bi_pos ht.le) 2)
    rw [← div_div, div_self h.ne', one_div]
  · filter_upwards [eventually_gt_atTop 0, hc.eventually_const_lt zero_lt_one] with t ht hu
    refine ⟨(secondValue_deriv t).neg.congr_deriv (by ring), modelC_deriv ht,
      mul_pos ?_ hu⟩
    exact mul_pos (mul_pos two_pos scale_pos) (pow_pos (bi_pos ht.le) 2)

theorem curvature_equiv :
    Tendsto (fun z => -dz 2 H z * z * K z ^ 2) (𝓝[>] 0) (𝓝 1) := by
  apply transfer
  have h := (curvature_ratio.mul (k_ratio.pow 2)).div modelZ_ratio one_ne_zero
  rw [one_pow, mul_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs := scale_pos
  have ht' := zero_lt_one.trans_le ht
  have hb := bi_pos ht'.le
  have hz := coord_pos ht'.le
  have hr := Real.sqrt_pos.mpr ht'
  rw [second_param (coord_bij.mapsTo ht), parameter_coord ht'.le]
  simp only [Pi.div_apply, modelC, modelZ, modelK]
  field_simp
  linear_combination 2 * secondValue t * K (airyZ t)^2 * scale_cube

end ThinFilm.Airy
