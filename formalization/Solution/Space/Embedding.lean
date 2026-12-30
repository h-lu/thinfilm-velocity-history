module

public import Solution.Space.Weight

/-! Continuous injections V → X → unweighted L², including the
pointwise estimate at the singular endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy
variable {y v : Profile} {z : ℝ}

theorem InV.meas (hy : InV y) : AEStronglyMeasurable y (dx 0 R) :=
  (hy.cts.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

theorem InV.weight_point (hy : InV y) (hz : z ∈ Icc 0 R) :
    ‖y z‖ ^ 2 / H z ^ 3 ≤ (z / H z) ^ 3 * ‖second y‖ ^ 2 := by
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hy.bound hz) 2)
    (pow_nonneg (wave_nonneg z) 3)).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hz.1, div_pow]
  ring

theorem InV.dry_limit (hy : InV y) :
    Tendsto (fun z => ‖y z‖ ^ 2 / H z ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h := (inv_wave_limit.pow 3).mul_const (‖second y‖ ^ 2)
  simp only [zero_pow (by decide : 3 ≠ 0), zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact .of_forall fun z => div_nonneg (sq_nonneg _) (pow_nonneg (wave_nonneg z) 3)
  · filter_upwards [Ioo_mem_nhdsGT length_pos] with z hz using hy.weight_point (Ioo_subset_Icc_self hz)

theorem InV.weight_majorant (hy : InV y) {C : ℝ} (hC : ∀ z ∈ Icc 0 R, z / H z ≤ C) :
    ∀ᵐ z ∂dx 0 R, ‖y z‖ ^ 2 / H z ^ 3 ≤ C ^ 3 * ‖second y‖ ^ 2 := by
  filter_upwards [dx_ae 0 R] with z hz
  have hz' := Ioo_subset_Icc_self hz
  exact (hy.weight_point hz').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hz'.1 (wave_nonneg _)) (hC z hz') 3) (sq_nonneg _))

theorem InV.memX (hy : InV y) : MemLp y 2 weight := by
  obtain ⟨C, _, h⟩ := wave_ratio_bound
  apply (weight_mem hy.meas).mpr
  have hc : ContinuousOn (fun z => ‖y z‖ ^ 2 / H z ^ 3) (Ioo 0 R) :=
    ((hy.cts.mono Ioo_subset_Icc_self).norm.pow 2).div
      ((wave_continuous.mono Ioo_subset_Icc_self).pow 3) (fun _ hz => pow_ne_zero _ (wave_pos hz).ne')
  apply (integrable_const (C ^ 3 * ‖second y‖ ^ 2)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [hy.weight_majorant h] with z hz
  rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (wave_nonneg _) _))]

theorem pivot_bound : ∃ C : ℝ, 0 < C ∧ ∀ y, InV y →
    MemLp y 2 weight ∧ ‖inX y‖ ≤ C * ‖second y‖ := by
  obtain ⟨C, hC, h⟩ := wave_ratio_bound
  have hR := length_pos
  refine ⟨√(R * C ^ 3), by positivity, fun y hy => ⟨hy.memX, ?_⟩⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), inX_norm_sq hy.memX,
    mul_pow, Real.sq_sqrt (by positivity)]
  have he := integral_mono_ae (weight_sq hy.memX) (integrable_const _) (hy.weight_majorant h)
  rwa [integral_const, dx_real hR.le, sub_zero, smul_eq_mul, ← mul_assoc] at he

theorem eqOn_of_dx_eq {a b : ℝ} (hab : a < b) (hy : ContinuousOn y (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (he : y =ᵐ[dx a b] v) : EqOn y v (Icc a b) := by
  rw [dx, Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne he hy hv

theorem InV.ext_X (hy : InV y) (hv : InV v) (he : inX y = inX v) : EqOn y v (Icc 0 R) :=
  eqOn_of_dx_eq length_pos hy.cts hv.cts ((inX_eq_iff hy.memX hv.memX).mp he)

theorem inX_profile (hy : InV y) : inX (profileV (inV y)) = inX y :=
  inX_congr (profileV_in _).memX ((dx_ae 0 R).mono fun _ hx => hy.profile (Ioo_subset_Icc_self hx))

def embeddingLin : V →ₗ[ℂ] X where
  toFun u := inX (profileV u)
  map_add' u v := by
    apply (inX_congr (v := profileV u + profileV v) (profileV_in _).memX
      ((dx_ae 0 R).mono fun _ hx => profileV_add u v (Ioo_subset_Icc_self hx))).trans
    exact square_add (profileV_in _).memX (profileV_in _).memX
  map_smul' c u := by
    apply (inX_congr (v := c • profileV u) (profileV_in _).memX
      ((dx_ae 0 R).mono fun _ hx => profileV_smul c u (Ioo_subset_Icc_self hx))).trans
    exact square_smul c (profileV_in _).memX

def embedding : V →L[ℂ] X :=
  embeddingLin.mkContinuous (Classical.choose pivot_bound) (by
    intro u
    have h := (Classical.choose_spec pivot_bound).2 _ (profileV_in u)
    rw [profileV_second] at h
    exact h.2)

theorem embedding_eval (u : V) : embedding u = inX (profileV u) := rfl

theorem InV.embedding (hy : InV y) : ThinFilm.embedding (inV y) = inX y := inX_profile hy

theorem X_flat_point {C : ℝ} (h : ∀ z ∈ Icc 0 R, H z ≤ C) (y : Profile) :
    ∀ᵐ z ∂dx 0 R, ‖y z‖ ^ 2 ≤ C ^ 3 * (‖y z‖ ^ 2 / H z ^ 3) := by
  filter_upwards [dx_ae 0 R] with z hz
  have hp := wave_pos hz
  exact le_trans (le_of_eq (mul_div_cancel₀ (‖y z‖ ^ 2) (pow_ne_zero 3 hp.ne')).symm)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (h z (Ioo_subset_Icc_self hz)) 3)
      (div_nonneg (sq_nonneg _) (by positivity)))

theorem X_flat (hy : MemLp y 2 weight) : MemLp y 2 (dx 0 R) := by
  obtain ⟨C, _, h⟩ := wave_bound
  have hm := hy.aestronglyMeasurable.mono_ac dx_weight
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((weight_sq hy).const_mul (C ^ 3)).mono' (hm.norm.pow 2)
  filter_upwards [X_flat_point h y] with z hz
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem X_flat_bound : ∃ C : ℝ, 0 < C ∧ ∀ y, MemLp y 2 weight →
    ‖squareClass (dx 0 R) y‖ ≤ C * ‖inX y‖ := by
  obtain ⟨C, hc, h⟩ := wave_bound
  refine ⟨√(C ^ 3), by positivity, fun y hy => ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), square_norm_sq (X_flat hy),
    mul_pow, Real.sq_sqrt (by positivity), inX_norm_sq hy, ← integral_const_mul]
  exact integral_mono_ae (X_flat hy).norm.integrable_sq
    ((weight_sq hy).const_mul (C ^ 3)) (X_flat_point h y)

end ThinFilm
