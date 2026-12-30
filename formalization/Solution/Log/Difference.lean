module

public import Solution.Log.TestInV

/-! Pointwise estimates comparing the trial with Ψ on the middle
interval. The cancellation H/z - H' is essential for square integrability. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.LogTest
open Airy Modes

variable {δ b z : ℝ}

def errorSq (δ b z : ℝ) := ‖(test δ - band δ b ψ) z‖^2 / H z^3

theorem error_integrable (hv : InV (test δ)) (hd : 0 < δ) (h : Zone b) :
    Integrable (errorSq δ b) (dx 0 R) :=
  weight_sq (hv.memX.sub (band_lp hd h.right.2 ψ_cts))

theorem error_outside (hx : z ∈ Ioo 0 R) (hz : z ∉ Ioo δ b) :
    errorSq δ b z = H z * gap δ z ^ 2 := by
  have hn := (wave_pos hx).ne'
  simp only [errorSq, Pi.sub_apply, band, indicator_of_notMem hz, sub_zero, test,
    complexify, Complex.norm_real, Real.norm_eq_abs, sq_abs, trial]
  field_simp

theorem error_inside (hz : z ∈ Ioo δ b) :
    errorSq δ b z = (trial δ z - ψ z)^2 / H z^3 := by
  simp only [errorSq, Pi.sub_apply, band, indicator_of_mem hz, test, complexify,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem wave_diff (hs : Size z) :
    |H z / z - dz 1 H z + z * dz 2 H z| ≤ 4 / K z ^ 2 := by
  have hp := hs.pos
  have hk := hs.kp
  have he : H z / z - dz 1 H z = -φ₂ z / z := by
    rw [φ₂]; field_simp; ring
  apply (abs_add_le ..).trans
  rw [he, abs_div, abs_neg, abs_of_pos hp, abs_mul, abs_of_pos hp]
  field_simp
  linarith [hs.defect, mul_le_mul_of_nonneg_left hs.curveHigh hp.le]

private theorem squares3 (p q r : ℝ) :
    (p-q-r)^2 ≤ 3 * p^2 + 3 * q^2 + 3 * r^2 := by
  nlinarith [sq_nonneg (p+q),sq_nonneg (p+r),sq_nonneg (q-r)]

private theorem decompose (hs : Size z) (hd : 0 < δ) :
    (trial δ z - ψ z)^2 / H z^3 ≤
    3 * (H z / z - dz 1 H z + z * dz 2 H z)^2 / H z +
    3 * H z * (δ/(z*(z+δ)))^2 + 3 * H z / (R+δ)^2 := by
  have hp := hs.pos
  have hh := hs.hp
  have hu := add_pos hp hd
  let p := H z / z - dz 1 H z + z * dz 2 H z
  let q := δ/(z*(z+δ))
  have he : trial δ z - ψ z = H z * (p - H z * q - H z / (R+δ)) := by
    unfold p q trial gap ψ
    field_simp
    ring
  rw [he, mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (squares3 ..)
    (sq_nonneg (H z))) (pow_nonneg hh.le 3)).trans_eq ?_
  dsimp only [p,q]
  rw [div_pow (H z)]
  field_simp

theorem error_middle_point (h : Zone b) (hd : 0 < δ) (hz : z ∈ Ioo δ b) :
    errorSq δ b z ≤
      96 * (1 / (z*K z^4)) + 6 * δ * K δ * (1/z^2) + 3/b^2 * H z := by
  have hs := h.part hd (Ioo_subset_Icc_self hz)
  have hx := hs.pos
  have hk := hs.kp
  have hh := hs.hp
  have hb := h.1
  have hδ := K_anti hd hs.unit.2 hz.1.le
  have hkδ := hk.trans_le hδ
  rw [error_inside hz]
  apply (decompose hs hd).trans
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have ht : z ≤ 2 * H z := (le_mul_of_one_le_right hx.le hs.k1).trans hs.low
    have he := pow_le_pow_left₀ (abs_nonneg _) (wave_diff hs) 2
    rw [sq_abs] at he
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
      hh.le).trans ?_
    field_simp
    linarith
  · have hH : H z ≤ 2*z*K δ :=
      hs.high.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
    have hq : δ / (z * (z+δ)) ≤ δ / z^2 := by
      rw [sq]
      exact div_le_div_of_nonneg_left hd.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le) hx.le)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 3))
      (pow_le_pow_left₀ (by positivity) hq 2) (sq_nonneg _) (by positivity)).trans
    field_simp
    linarith [hz.1]
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hb.le (h.right.2.trans (le_add_of_nonneg_right hd.le)) _)

theorem error_left_point (h : Zone δ) (hz : z ∈ Ioo 0 δ) :
    errorSq δ b z ≤ 2/δ * K z := by
  have hs := h.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hp := hz.1
  have hd := h.1
  rw [error_outside hs.film (fun hx => hz.2.not_gt hx.1)]
  have ht := (gap_abs hd (Ioo_subset_Icc_self hs.film)).trans
    (one_div_le_one_div_of_le hd (le_add_of_nonneg_left hp.le))
  rw [← sq_abs]
  apply (mul_le_mul hs.high (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (sq_nonneg _) (by positivity)).trans
  field_simp
  exact hz.2.le

theorem error_right_point (hd : 0 < δ) (hb : 0 < b) (hz : z ∈ Ioo b R) :
    errorSq δ b z ≤ 1/b^2 * H z := by
  have hp : z ∈ Ioo 0 R := ⟨hb.trans hz.1,hz.2⟩
  rw [error_outside hp (fun hx => hz.1.not_gt hx.2), mul_comm _ (H z)]
  have ht := (gap_abs hd (Ioo_subset_Icc_self hp)).trans (one_div_le_one_div_of_le hb
    (hz.1.le.trans (le_add_of_nonneg_right hd.le)))
  rw [← sq_abs, ← one_pow 2, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) (wave_pos hp).le

end ThinFilm.LogTest
