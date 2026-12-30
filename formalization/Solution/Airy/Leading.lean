module

public import Solution.Airy.Growth

/-! Leading height and slope equivalents. We compare 3 log(1/z) with
(2 c √t)³ by comparing their derivatives before taking a cube root. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def modelK (t : ℝ) := 2 * scale * √t
def logZ (t : ℝ) := 3 * Real.log (1 / airyZ t)

theorem modelK_pos {t : ℝ} (ht : 0 < t) : 0 < modelK t :=
  mul_pos (mul_pos two_pos scale_pos) (Real.sqrt_pos.mpr ht)

theorem modelK_top : Tendsto modelK atTop atTop :=
  Real.tendsto_sqrt_atTop.const_mul_atTop (mul_pos two_pos scale_pos)

theorem cubic_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => modelK t ^ 3) (6*√t) t := by
  have hs := Real.sqrt_pos.mpr ht
  refine (((Real.hasDerivAt_sqrt ht.ne').const_mul (2*scale)).pow 3).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp
  linear_combination 12 * (√t)^2 * scale_cube

theorem logZ_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logZ (3 / (Bi t ^ 2 * airyZ t)) t := by
  have hb := bi_pos ht.le
  have hz := coord_pos ht.le
  have he : logZ = fun x => 3 * (-Real.log (airyZ x)) := by
    ext x
    rw [logZ, one_div, Real.log_inv]
  rw [he]
  refine (((coord_deriv ht.le).log hz.ne').neg.const_mul 3).congr_deriv ?_
  field_simp

theorem logZ_ratio : Tendsto (fun t => logZ t / modelK t ^ 3) atTop (𝓝 1) := by
  apply ratio_top (df := fun t => 3 / (Bi t ^ 2 * airyZ t)) (dg := fun t => 6 * √t)
    _ ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp modelK_top)
  · apply modelZ_ratio.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hb := bi_pos ht.le
    have hz := coord_pos ht.le
    have hs := Real.sqrt_pos.mpr ht
    unfold modelZ
    field_simp
    norm_num
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact ⟨logZ_deriv ht, cubic_deriv ht, by positivity⟩

theorem k_ratio : Tendsto (fun t => K (airyZ t) / modelK t) atTop (𝓝 1) := by
  have h := logZ_ratio.rpow_const (p := (1/3:ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, coord_zero.eventually_lt_const zero_lt_one] with t ht hzt
  have hz := coord_pos ht.le
  have h0 : 0 < logZ t := mul_pos (by norm_num) (Real.log_pos (by rwa [lt_div_iff₀ hz, one_mul]))
  have hk := modelK_pos ht
  rw [Real.div_rpow h0.le (pow_nonneg hk.le _),
    show (1:ℝ)/3 = (↑(3:ℕ):ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hk.le (by decide)]
  simp only [K, logZ, Nat.cast_ofNat, one_div]

theorem height_equiv : Tendsto (fun z => H z / (z*K z)) (𝓝[>] 0) (𝓝 1) := by
  apply transfer
  have h := modelZ_ratio.div k_ratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs := scale_pos
  have ht' := zero_lt_one.trans_le ht
  have hb := bi_pos ht'.le
  have hz := coord_pos ht'.le
  have hr := Real.sqrt_pos.mpr ht'
  simp only [value_coord ht, value, modelZ, modelK, Pi.div_apply]
  field_simp

theorem slope_equiv : Tendsto (fun z => dz 1 H z / K z) (𝓝[>] 0) (𝓝 1) := by
  apply transfer
  have h := normalized_limit.div k_ratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hs := scale_pos
  have ht' := zero_lt_one.trans_le ht
  have hb := bi_pos ht'.le
  have hr := Real.sqrt_pos.mpr ht'
  simp only [first_coord ht, first, normalized, modelK, Pi.div_apply]
  field_simp

end ThinFilm.Airy
