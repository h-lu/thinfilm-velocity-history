module

public import Solution.Space.Coordinates

/-! The singular measure and the weighted pivot. We use equivalence of
null sets only on the open interval where H is strictly positive. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

theorem wave_nonneg (z : ℝ) : 0 ≤ H z := by
  by_cases h : z ∈ Ioc 0 R
  · exact (positive h).le
  · simp [H, h]

theorem wave_pos {z : ℝ} (hz : z ∈ Ioo 0 R) : 0 < H z :=
  positive (Ioo_subset_Ioc_self hz)

theorem inv_wave_limit : Tendsto (fun z => z / H z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := height_equiv.inv₀ one_ne_zero
  apply (h.div_atTop K_top).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz
  have hk := K_pos hz
  simp only [inv_div]
  field_simp

theorem inv_wave_cts : ContinuousOn (fun z => z / H z) (Icc 0 R) := by
  intro z hz
  rcases hz.1.eq_or_lt with rfl|h
  · apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    simpa only [zero_div] using inv_wave_limit
  · exact continuousWithinAt_id.div (wave_continuous z hz) (positive ⟨h, hz.2⟩).ne'

theorem wave_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Icc 0 R, z / H z ≤ C := by
  obtain ⟨M, h⟩ := isCompact_Icc.exists_bound_of_continuousOn inv_wave_cts
  refine ⟨max M 1, lt_max_of_lt_right zero_lt_one, fun z hz => ?_⟩
  exact (le_abs_self _).trans ((h z hz).trans (le_max_left ..))

theorem wave_bound : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Icc 0 R, H z ≤ C := by
  obtain ⟨M, h⟩ := isCompact_Icc.exists_bound_of_continuousOn wave_continuous
  refine ⟨max M 1, lt_max_of_lt_right zero_lt_one, fun z hz => ?_⟩
  exact (le_abs_self _).trans ((h z hz).trans (le_max_left ..))

theorem wave_meas : AEMeasurable H (dx 0 R) :=
  (wave_continuous.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo

theorem density_meas :
    AEMeasurable (fun z => ENNReal.ofReal (H z ^ 3)⁻¹) (dx 0 R) :=
  (wave_meas.pow_const 3).inv.ennreal_ofReal

theorem weight_dx : weight ≪ dx 0 R := withDensity_absolutelyContinuous _ _

theorem dx_weight : dx 0 R ≪ weight := by
  apply withDensity_absolutelyContinuous' density_meas
  filter_upwards [dx_ae 0 R] with z hz
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (wave_pos hz) _))).ne'

theorem weight_ae : ∀ᵐ z ∂weight, z ∈ Ioo 0 R :=
  (dx_ae 0 R).filter_mono weight_dx.ae_le

theorem weight_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} :
    Integrable g weight ↔ Integrable (fun z => (H z ^ 3)⁻¹ • g z) (dx 0 R) := by
  rw [weight, integrable_withDensity_iff_integrable_smul₀' density_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (wave_nonneg _) 3))]

theorem weight_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    (∫ z, g z ∂weight) = ∫ z, (H z ^ 3)⁻¹ • g z ∂dx 0 R := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul₀ density_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (wave_nonneg _) 3))]

variable {y v : Profile}

theorem weight_mem (h : AEStronglyMeasurable y (dx 0 R)) :
    MemLp y 2 weight ↔ Integrable (fun z => ‖y z‖ ^ 2 / H z ^ 3) (dx 0 R) := by
  rw [memLp_two_iff_integrable_sq_norm (h.mono_ac weight_dx), weight_integrable]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem weight_sq (h : MemLp y 2 weight) :
    Integrable (fun z => ‖y z‖ ^ 2 / H z ^ 3) (dx 0 R) :=
  (weight_mem (h.aestronglyMeasurable.mono_ac dx_weight)).mp h

theorem inX_norm_sq (h : MemLp y 2 weight) :
    ‖inX y‖ ^ 2 = ∫ z, ‖y z‖ ^ 2 / H z ^ 3 ∂dx 0 R := by
  rw [inX, square_norm_sq h, weight_integral]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem weight_integrable_complex :
    Integrable y weight ↔ Integrable (fun z => y z / (H z : ℂ) ^ 3) (dx 0 R) := by
  rw [weight_integrable]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, mul_comm]

theorem weight_integral_complex (y : Profile) :
    (∫ z, y z ∂weight) = ∫ z, y z / (H z : ℂ) ^ 3 ∂dx 0 R := by
  rw [weight_integral]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, mul_comm]

theorem weight_product (hv : MemLp v 2 weight) (hy : MemLp y 2 weight) :
    Integrable (fun z => y z * conj (v z) / (H z : ℂ) ^ 3) (dx 0 R) :=
  weight_integrable_complex.mp (hy.integrable_mul hv.star)

theorem inX_inner (hv : MemLp v 2 weight) (hy : MemLp y 2 weight) :
    inner ℂ (inX v) (inX y) = ∫ z, y z * conj (v z) / (H z : ℂ) ^ 3 ∂dx 0 R :=
  (square_inner hv hy).trans (weight_integral_complex _)

theorem inX_ae (hy : MemLp y 2 weight) : (inX y : Profile) =ᵐ[dx 0 R] y :=
  (square_ae hy).filter_mono dx_weight.ae_le

theorem inX_congr (hy : MemLp y 2 weight) (he : y =ᵐ[dx 0 R] v) : inX y = inX v :=
  square_congr hy (he.filter_mono weight_dx.ae_le)

theorem inX_eq_iff (hy : MemLp y 2 weight) (hv : MemLp v 2 weight) :
    inX y = inX v ↔ y =ᵐ[dx 0 R] v := by
  refine ⟨fun h => ?_, inX_congr hy⟩
  have h' := inX_ae hy
  rw [h] at h'
  exact h'.symm.trans (inX_ae hv)

@[simp] theorem inX_repr (f : X) : inX f = f := square_repr f

end ThinFilm
