module

public import Solution.Log.Trial

/-! Uniform second derivative estimates for the regularized test. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.LogTest
open Airy Modes

variable {δ z b M : ℝ}

theorem curve_bound (hd : 0 < δ) (hz : z ∈ Ioc 0 R) (hm : 0 ≤ M)
    (hh : H z ≤ z * M) (h₁ : |dz 1 H z| ≤ M) (h₂ : |H z * dz 2 H z| ≤ M^2) :
    |curveT δ z| ≤ 10 * M^2 / (z+δ) := by
  have hs := add_pos hz.1 hd
  have h₀ := (positive hz).le
  have hH := hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) hm)
  have hsq : |dz 1 H z ^ 2| ≤ M^2 := by
    rw [← sq_abs, abs_of_nonneg (sq_nonneg |dz 1 H z|)]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have ha : |2 * (dz 1 H z ^ 2 + H z * dz 2 H z) * gap δ z| ≤ 4 * M^2 / (z+δ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
      (add_le_add hsq h₂)) (by norm_num : (0:ℝ) ≤ 2)) (gap_abs hd (Ioc_subset_Icc_self hz))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb : |4 * H z * dz 1 H z / (z+δ)^2| ≤ 4 * M^2 / (z+δ) := by
    rw [abs_div, abs_of_pos (pow_pos hs _), abs_mul, abs_of_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h₀)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 4))
        h₁ (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ (z+δ)^2)).trans_eq ?_
    field_simp
  have hc : |2 * H z ^ 2 / (z+δ)^3| ≤ 2 * M^2 / (z+δ) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * H z ^ 2 / (z+δ)^3)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hH 2)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (z+δ)^3)).trans_eq ?_
    field_simp
  exact (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add ha hb)) hc).trans_eq
    (by ring))

theorem curve_small (hd : 0 < δ) (hs : Size z) :
    |curveT δ z| ≤ 40 * K z ^ 2 / (z+δ) := by
  have hk := hs.kp
  apply (curve_bound (M := 2 * K z) hd (Ioo_subset_Ioc_self hs.film)
    (by positivity) (hs.high.trans_eq (by ring)) hs.φ₁_bound ?_).trans_eq (by ring)
  refine hs.μ₃_bound.trans ?_
  rw [div_le_iff₀ hk]
  linarith [hs.k3]

theorem curve_sq_small (hd : 0 < δ) (hs : Size z) :
    curveT δ z ^ 2 ≤ 1600 * K z ^ 4 / (z+δ)^2 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (curve_small hd hs) 2).trans_eq (by rw [div_pow]; ring)

theorem curve_far (hb : b ∈ Ioo 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, ∀ z ∈ Icc b R, |curveT δ z| ≤ C := by
  let m := fun x => 1 + |H x / x| + |dz 1 H x| + |H x * dz 2 H x|
  have hsub := Icc_subset_Ioc hb.1 (le_refl R)
  have hH := wave_continuous.mono (Icc_subset_Icc hb.1.le (le_refl R))
  have hc : ContinuousOn m (Icc b R) :=
    ((continuousOn_const.add ((hH.div continuousOn_id
      (fun _ hx => (hb.1.trans_le hx.1).ne')).abs)).add ((wave_jet_cts 1).mono hsub).abs).add
      (hH.mul ((wave_jet_cts 2).mono hsub)).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hu (x : ℝ) (hx : x ∈ Icc b R) : m x ≤ M := (le_abs_self _).trans (hM _ hx)
  have h1 : 1 ≤ M := by
    have h := hu b (left_mem_Icc.mpr hb.2.le)
    unfold m at h
    linarith [abs_nonneg (H b / b), abs_nonneg (dz 1 H b), abs_nonneg (H b * dz 2 H b)]
  have hm := zero_lt_one.trans_le h1
  have hp := hb.1
  refine ⟨10 * M^2 / b, by positivity, fun δ hd z hz => ?_⟩
  have hx := hu z hz
  unfold m at hx
  have h₂ := abs_nonneg (dz 1 H z)
  have h₃ := abs_nonneg (H z * dz 2 H z)
  have h₄ := abs_nonneg (H z / z)
  apply (curve_bound (M := M) hd (hsub hz) hm.le ?_ (by linarith) ?_).trans
  · exact div_le_div_of_nonneg_left (by positivity) hp
      (hz.1.trans (le_add_of_nonneg_right hd.le))
  · rw [mul_comm, ← div_le_iff₀ (hsub hz).1]
    linarith [le_abs_self (H z / z)]
  · exact le_trans (by linarith : |H z * dz 2 H z| ≤ M)
      (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 2 by decide))

end ThinFilm.LogTest
