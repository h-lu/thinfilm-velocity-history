module

public import Solution.Trace.Limit

/-! The linear source f/H³ for f ∈ V. For the trace integral we keep
the sharper z^{-1/2} K^{-1} majorant. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

variable {b z : ℝ} {y f : Profile}

theorem Modes.Size.inv_cube {r : ℝ} (hs : Size z) (hr : 0 ≤ r) :
    r / H z ^ 3 ≤ 8 * r / (z^3 * K z^3) := by
  have hz := hs.pos
  have hk := hs.kp
  rw [div_le_div_iff₀ (pow_pos hs.hp 3) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs.lower_cube hr).trans_eq (by ring)

theorem Modes.Size.source_point (hs : Size z) (hf : InV f) :
    ‖f z‖ / H z^3 ≤ 8 * ‖second f‖ / (z^2 * K z^6) := by
  have hz := hs.pos
  have hk := hs.kp
  apply (hs.inv_cube (norm_nonneg (f z))).trans
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.bound (Ioo_subset_Icc_self hs.film)) (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ z^3 * K z^3)).trans
  calc
    _ = (8 * ‖second f‖ / (z^2 * K z^6)) * (√z * K z^3) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs.sqrt

theorem linear_forcing (hy : InD y) (hf : InV f) (he : B y = inX f) (h : Zone b) :
    Forcing 6 b (‖B y‖ + 8 * ‖second f‖) y := by
  refine ⟨hy,h,by positivity,le_add_of_nonneg_right (by positivity),?_⟩
  have hq : (B y : Profile) =ᵐ[dx 0 R] f := by rw [he]; exact inX_ae hf.memX
  filter_upwards [dx_ae 0 b, hq.filter_mono (ae_mono (dx_le le_rfl h.right.2))] with x hx hx'
  have hs := h.2 x (Ioo_subset_Ioc_self hx)
  rw [source, wave, hx', norm_div, norm_pow, Complex.norm_of_nonneg hs.hp.le]
  exact (hs.source_point hf).trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))

theorem traceIntegrand_cts (hf : InV f) : ContinuousOn (traceIntegrand f) (Ioc 0 R) :=
  ((Complex.continuous_ofReal.comp_continuousOn ψ_cts).mul (hf.cts.mono Ioc_subset_Icc_self)).div
    ((wave_complex_cts.mono Ioc_subset_Icc_self).pow 3) (fun _ hx => pow_ne_zero _ (wave_complex_ne hx))

theorem traceIntegrand_point (hs : Size z) (hf : InV f) :
    ‖traceIntegrand f z‖ ≤ 64 * ‖second f‖ / K z / √z := by
  have hz := hs.pos
  have hk := hs.kp
  rw [traceIntegrand, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_of_nonneg hs.hp.le, mul_div_assoc]
  refine (mul_le_mul hs.ψ_bound (hs.inv_cube (norm_nonneg _))
    (div_nonneg (norm_nonneg _) (pow_nonneg hs.hp.le _)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.bound (Ioo_subset_Icc_self hs.film)) (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ z^3 * K z^3)) (by positivity : 0 ≤ 8*z*K z^2)).trans_eq ?_
  have hp := Real.sqrt_pos.mpr hz
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

theorem trace_cutoff (h : Zone b) (hf : InV f) :
    Integrable (traceIntegrand f) (dx 0 b) ∧
    (∫ z, ‖traceIntegrand f z‖ ∂dx 0 b) ≤ 128 * √b / K b * ‖second f‖ := by
  have hk := h.size.kp
  have hi (a : ℝ) (ha : a ∈ Ioo 0 b) : Integrable (traceIntegrand f) (dx a b) :=
    (memLp_cts ((traceIntegrand_cts hf).mono (Icc_subset_Ioc ha.1 h.right.2))).integrable (by norm_num)
  have hm : ∀ᵐ z ∂dx 0 b, ‖traceIntegrand f z‖ ≤ 64 * ‖second f‖ / K b / √z := by
    filter_upwards [dx_ae 0 b] with z hz
    exact (traceIntegrand_point (h.2 z (Ioo_subset_Ioc_self hz)) hf).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hk
        (K_anti hz.1 h.size.unit.2 hz.2.le)) (Real.sqrt_nonneg _))
  have he := dry_sqrt_bound h.1 hi (by positivity) hm
  exact ⟨he.1, he.2.trans_eq (by ring)⟩

theorem trace_repr (hy : InD y) (hf : InV f) (he : B y = inX f) (h : Zone b) :
    intercept b y = -map₂ b h.right (inX f) + ∫ z, traceIntegrand f z ∂dx 0 b := by
  rw [intercept, ← he, eval₂ hy h.right]
  congr 1
  have hq : (B y : Profile) =ᵐ[dx 0 R] f := by rw [he]; exact inX_ae hf.memX
  apply integral_congr_ae
  filter_upwards [hq.filter_mono (ae_mono (dx_le le_rfl h.right.2))] with x hx
  rw [term, source, wave, hx, traceIntegrand, mul_div_assoc]

end ThinFilm
