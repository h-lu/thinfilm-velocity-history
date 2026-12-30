module

public import Solution.Space.Embedding
public import Solution.Space.Hardy

/-! Absolute convergence and continuity of the convection term of the
form. The Hardy majorant is real and nonnegative in both slots. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

def envelope (y : Profile) := average (fun z => ‖dz 2 y z‖)
def drift (y v : Profile) (z : ℝ) := dz 1 y z * conj (v z) / (H z : ℂ)^3

variable {z : ℝ} {y v : Profile}

theorem InV.envelope_lp (hy : InV y) : MemLp (envelope y) 2 (dx 0 R) :=
  (hardy length_pos hy.curve_mem.norm).1

theorem InV.envelope_norm (hy : InV y) :
    ‖squareClass (dx 0 R) (envelope y)‖ ≤ 2 * ‖second y‖ := by
  simpa only [envelope, second, square_norm_norm hy.curve_mem] using
    (hardy length_pos hy.curve_mem.norm).2

theorem InV.slope_envelope (hy : InV y) (hz : z ∈ Ioc 0 R) :
    ‖dz 1 y z‖ ≤ z * envelope y z := by
  rw [hy.slope (Ioc_subset_Icc_self hz), envelope, average, mul_div_cancel₀ _ hz.1.ne']
  exact norm_primitive_le hz.1.le _

theorem InV.envelope_nonneg (hy : InV y) (hz : z ∈ Ioc 0 R) : 0 ≤ envelope y z :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hy.slope_envelope hz)) hz.1

theorem InV.envelope_bound (hy : InV y) (hz : z ∈ Ioc 0 R) :
    ‖y z‖ ≤ z^2 * envelope y z := by
  have hz' := Ioc_subset_Icc_self hz
  rw [hy.bend_eq hz', envelope, average, sq, mul_assoc, mul_div_cancel₀ _ hz.1.ne']
  exact prim_majorant hy.curve_mem hz'

theorem drift_point (hy : InV y) (hv : InV v) {C : ℝ}
    (h : ∀ z ∈ Icc 0 R, z / H z ≤ C) (hz : z ∈ Ioo 0 R) :
    ‖drift y v z‖ ≤ C ^ 3 * (envelope y z * envelope v z) := by
  have h0 := Ioo_subset_Ioc_self hz
  have hp := wave_pos hz
  rw [drift, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hp.le, Complex.norm_conj]
  calc
    _ ≤ (z * envelope y z) * (z^2 * envelope v z) / H z ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul (hy.slope_envelope h0) (hv.envelope_bound h0)
        (norm_nonneg _) ((norm_nonneg _).trans (hy.slope_envelope h0))) (by positivity)
    _ = (z / H z)^3 * (envelope y z * envelope v z) := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hz.1.le hp.le) (h z (Ioo_subset_Icc_self hz)) 3)
      (mul_nonneg (hy.envelope_nonneg h0) (hv.envelope_nonneg h0))

theorem drift_cts (hy : InV y) (hv : InV v) : ContinuousOn (drift y v) (Ioc 0 R) := by
  have hc := hy.slope_cts.mul (Complex.continuous_conj.comp_continuousOn hv.cts)
  exact (hc.mono Ioc_subset_Icc_self).div
    ((Complex.continuous_ofReal.comp_continuousOn (wave_continuous.mono Ioc_subset_Icc_self)).pow 3)
    fun _ hz => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (positive hz).ne')

theorem drift_integrable (hy : InV y) (hv : InV v) : Integrable (drift y v) (dx 0 R) := by
  obtain ⟨C, _, h⟩ := wave_ratio_bound
  have hi := (hy.envelope_lp.integrable_mul hv.envelope_lp).const_mul (C ^ 3)
  exact hi.mono' (((drift_cts hy hv).mono Ioo_subset_Ioc_self).aestronglyMeasurable
    measurableSet_Ioo) ((dx_ae 0 R).mono fun _ hz => drift_point hy hv h hz)

theorem curvature_integrable (hy : InV y) (hv : InV v) :
    Integrable (fun z => dz 2 y z * conj (dz 2 v z)) (dx 0 R) :=
  hy.curve_mem.integrable_mul hv.curve_mem.star

theorem form_split (hy : InV y) (hv : InV v) :
    form y v = inner ℂ (second v) (second y) + 2 * ∫ z, drift y v z ∂dx 0 R := by
  rw [second, second, square_inner hv.curve_mem hy.curve_mem]
  rfl

theorem drift_bound (hy : InV y) (hv : InV v) {C : ℝ} (hC : 0 < C)
    (h : ∀ z ∈ Icc 0 R, z / H z ≤ C) :
    ‖∫ z, drift y v z ∂dx 0 R‖ ≤ C ^ 3 * ((2 * ‖second y‖) * (2 * ‖second v‖)) := by
  have hi := (hy.envelope_lp.integrable_mul hv.envelope_lp).const_mul (C ^ 3)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (drift_integrable hy hv).norm hi
    ((dx_ae 0 R).mono fun _ hz => drift_point hy hv h hz)).trans ?_
  change (∫ z, C ^ 3 * (envelope y z * envelope v z) ∂dx 0 R) ≤ _
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_integral_le hy.envelope_lp hv.envelope_lp).trans
    (mul_le_mul hy.envelope_norm hv.envelope_norm (norm_nonneg _) (by positivity))

theorem form_bound : ∃ C : ℝ, 0 < C ∧ ∀ y v, InV y → InV v →
    ‖form y v‖ ≤ C * ‖second y‖ * ‖second v‖ := by
  obtain ⟨C,hC,h⟩ := wave_ratio_bound
  refine ⟨1 + 8 * C^3, by positivity, fun y v hy hv => ?_⟩
  rw [form_split hy hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  apply (add_le_add (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left
    (drift_bound hy hv hC h) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  ring

end ThinFilm
