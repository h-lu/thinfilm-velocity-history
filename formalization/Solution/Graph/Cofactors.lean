module

public import Solution.Graph.Scales

/-! Pointwise mode and cofactor estimates on the common neighborhood.
The denominator H³ is retained in the quadratic estimates, as required
for Cauchy–Schwarz in the singular pivot. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

theorem μ₁_cts : ContinuousOn μ₁ (Ioc 0 R) := by
  have h := wave_continuous.mono Ioc_subset_Icc_self
  exact h.mul ((h.sub (continuousOn_id.mul (wave_jet_cts 1))).add
    (((continuousOn_id.pow 2).div_const 2).mul (wave_jet_cts 2)))

theorem ψ_cts : ContinuousOn ψ (Ioc 0 R) :=
  (wave_continuous.mono Ioc_subset_Icc_self).mul ((wave_jet_cts 1).sub
    (continuousOn_id.mul (wave_jet_cts 2)))

theorem μ₃_cts : ContinuousOn μ₃ (Ioc 0 R) :=
  (wave_continuous.mono Ioc_subset_Icc_self).mul (wave_jet_cts 2)

namespace Size

variable {z : ℝ}

theorem φ₁_bound (h : Size z) : |φ₁ z| ≤ 2 * K z := by
  rw [φ₁, abs_of_nonneg (zero_le_one.trans h.slopeLow)]
  exact h.slopeHigh

theorem φ₂_bound (h : Size z) : |φ₂ z| ≤ 2 * z / K z ^ 2 :=
  (le_div_iff₀ (pow_pos h.kp _)).mpr h.defect

theorem φ₃_bound (h : Size z) : |φ₃ z| ≤ 3 * z^2 * K z := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg z) (by norm_num : (0:ℝ) ≤ 2)),
    abs_of_pos h.pos, abs_of_pos h.hp, abs_of_nonneg (zero_le_one.trans h.slopeLow)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.slopeHigh (by positivity))
    (mul_le_mul_of_nonneg_left h.high h.pos.le)).trans_eq (by ring)

theorem μ₁_bound (h : Size z) : |μ₁ z| ≤ 6 * z^2 / K z := by
  have hz := h.pos
  have hk := h.kp
  have h' : |H z - z * dz 1 H z + z^2/2 * dz 2 H z| ≤ 3 * z / K z^2 := by
    apply (abs_add_le ..).trans
    rw [abs_sub_comm, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg z) (by norm_num : (0:ℝ) ≤ 2))]
    apply (le_div_iff₀ (by positivity)).mpr
    change (|φ₂ z| + z^2/2 * |dz 2 H z|) * K z^2 ≤ 3*z
    linarith [h.defect, mul_le_mul_of_nonneg_left h.curveHigh hz.le]
  rw [μ₁, abs_mul, abs_of_pos h.hp]
  refine (mul_le_mul h.high h' (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem ψ_bound (h : Size z) : |ψ z| ≤ 8 * z * K z^2 := by
  have hz := h.pos
  have hk := h.kp
  have hc : z * |dz 2 H z| ≤ 2 * K z := by
    apply (mul_le_mul_iff_left₀ (pow_pos hk 2)).mp
    linarith [h.k3, h.curveHigh]
  have hd : |dz 1 H z - z * dz 2 H z| ≤ 4 * K z := by
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_pos hz, abs_of_nonneg (zero_le_one.trans h.slopeLow)]
    linarith [h.slopeHigh]
  rw [ψ, abs_mul, abs_of_pos h.hp]
  exact (mul_le_mul h.high hd (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem μ₃_bound (h : Size z) : |μ₃ z| ≤ 4 / K z := by
  have hz := h.pos
  have hk := h.kp
  rw [μ₃, abs_mul, abs_of_pos h.hp]
  refine (mul_le_mul_of_nonneg_right h.high (abs_nonneg _)).trans ?_
  rw [le_div_iff₀ hk]
  linarith [h.curveHigh]

theorem weighted {v m : ℝ} (h : Size z) (hm : |m| ≤ v) :
    m^2 / H z ^ 3 ≤ 8 * v^2 / (z^3 * K z^3) := by
  have h' := h.lower_cube
  have hz := h.pos
  have hk := h.kp
  have he : m^2 ≤ v^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [div_le_div_iff₀ (pow_pos h.hp _) (by positivity)]
  exact (mul_le_mul he h' (by positivity) (sq_nonneg _)).trans_eq (by ring)

theorem w₁ (h : Size z) : μ₁ z ^ 2 / H z ^ 3 ≤ 288 * z / K z^5 := by
  have hz := h.pos
  have hk := h.kp
  refine (h.weighted h.μ₁_bound).trans_eq ?_
  field_simp
  ring

theorem w₂ (h : Size z) : ψ z ^ 2 / H z ^ 3 ≤ 512 * (K z / z) := by
  have hz := h.pos
  have hk := h.kp
  refine (h.weighted h.ψ_bound).trans_eq ?_
  field_simp
  ring

theorem w₃ (h : Size z) : μ₃ z ^ 2 / H z ^ 3 ≤ 128 / (z^3 * K z^5) := by
  have hz := h.pos
  have hk := h.kp
  refine (h.weighted h.μ₃_bound).trans_eq ?_
  field_simp
  ring

end Size
end ThinFilm.Modes
