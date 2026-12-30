module

public import Solution.Space.Drift

/-! Real part of the form. The nonnegative integral is first evaluated
away from zero. Its finiteness follows by passing to the limit using
the vanishing boundary quotient and the integrable drift. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_set {x : ℝ} {s t : Set ℝ} (n : ℕ) (f : ℝ → F) (h : s =ᶠ[𝓝 x] t) :
    iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_congr_set h n]

theorem jet_local {a b c x : ℝ} (n : ℕ) (f : ℝ → F) (ha : a < x) (hc : c < x) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDerivWithin n f (Icc c b) x := by
  apply jet_set
  filter_upwards [eventually_gt_nhds ha, eventually_gt_nhds hc] with z h₁ h₂
  exact (iff_of_true h₁.le h₂.le |>.and Iff.rfl)

theorem dz_local {a x : ℝ} (n : ℕ) (f : ℝ → F) (ha : 0 < a) (hx : a < x) :
    dz n f x = iteratedDerivWithin n f (Icc a R) x :=
  jet_local n f (ha.trans hx) hx
end

theorem wave_jet_cts (n : ℕ) : ContinuousOn (dz n H) (Ioc 0 R) := by
  apply (smooth.continuousOn_iteratedDerivWithin (m := n) (by simp)
    (uniqueDiffOn_Ioc _ _)).congr
  intro x hx
  apply jet_set
  filter_upwards [eventually_gt_nhds hx.1] with y hy
  exact (iff_of_true hy.le hy |>.and Iff.rfl)

variable {y : Profile} {c z : ℝ}

def diss (y : Profile) (z : ℝ) := dz 1 H z * ‖y z‖ ^ 2 / H z ^ 4
def energy (y : Profile) (z : ℝ) := ‖y z‖ ^ 2 / H z ^ 3

theorem InV.deriv (hy : InV y) (hz : z ∈ Ioo 0 R) : HasDerivAt y (dz 1 y z) z :=
  (hy.1.first (by decide) (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

theorem diss_cts (hy : InV y) : ContinuousOn (diss y) (Ioc 0 R) :=
  ((wave_jet_cts 1).mul ((hy.cts.mono Ioc_subset_Icc_self).norm.pow 2)).div
    ((wave_continuous.mono Ioc_subset_Icc_self).pow 4) (fun _ hz => pow_ne_zero _ (positive hz).ne')

theorem diss_nonneg (y : Profile) (hz : z ∈ Ioo 0 R) : 0 ≤ diss y z :=
  div_nonneg (mul_nonneg (increasing (Ioo_subset_Ioc_self hz)).le (sq_nonneg _))
    (pow_nonneg (wave_pos hz).le _)

theorem energy_cts (hy : InV y) : ContinuousOn (energy y) (Ioc 0 R) :=
  ((hy.cts.mono Ioc_subset_Icc_self).norm.pow 2).div
    ((wave_continuous.mono Ioc_subset_Icc_self).pow 3) (fun _ hz => pow_ne_zero _ (positive hz).ne')

theorem energy_deriv (hy : InV y) (hz : z ∈ Ioo 0 R) :
    HasDerivAt (energy y) (2 * (drift y y z).re - 3 * diss y z) z := by
  have hp := wave_pos hz
  have h := (hy.deriv hz).norm_sq.div ((H_deriv hz).pow 3) (pow_ne_zero 3 hp.ne')
  apply h.congr_deriv
  have hr : inner ℝ (y z) (dz 1 y z) = (dz 1 y z * conj (y z)).re := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    rfl
  simp only [drift, diss, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    hr, Nat.cast_ofNat, Pi.pow_apply]
  field_simp
  ring

theorem diss_local (hy : InV y) (hc : c ∈ Ioo 0 R) : Integrable (diss y) (dx c R) :=
  (memLp_cts ((diss_cts hy).mono (Icc_subset_Ioc hc.1 le_rfl))).integrable (by norm_num)

theorem diss_truncated (hy : InV y) (hc : c ∈ Ioo 0 R) :
    (∫ z, diss y z ∂dx c R) = (2 * (∫ z, (drift y y z).re ∂dx c R) + energy y c) / 3 := by
  have hi : Integrable (fun z => (drift y y z).re) (dx c R) :=
    ((drift_integrable hy hy).mono_measure (dx_le hc.1.le le_rfl)).re
  have hj := diss_local hy hc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun z => 2 * (drift y y z).re - 3 * diss y z) hc.2.le
    ((energy_cts hy).mono (Icc_subset_Ioc hc.1 le_rfl))
    (fun _ hz => energy_deriv hy ⟨hc.1.trans hz.1, hz.2⟩)
    (dx_interval hc.2.le ((hi.const_mul 2).sub (hj.const_mul 3)))
  have h0 : energy y R = 0 := by simp [energy, hy.2.2.2]
  rw [integral_dx hc.2.le, integral_sub (hi.const_mul 2) (hj.const_mul 3),
    integral_const_mul, integral_const_mul, h0] at h
  linarith

theorem diss_eval (hy : InV y) : Integrable (diss y) (dx 0 R) ∧
    (∫ z, diss y z ∂dx 0 R) = 2 * (∫ z, drift y y z ∂dx 0 R).re / 3 := by
  apply dx_of_limit length_pos (fun _ => diss_local hy) (fun _ => diss_nonneg y)
  have hi : Integrable (fun z => (drift y y z).re) (dx 0 R) := (drift_integrable hy hy).re
  have hl := (((dx_limit length_pos hi).const_mul 2).add hy.dry_limit).div_const 3
  rw [add_zero, show (∫ z, (drift y y z).re ∂dx 0 R) = _ from
    integral_re (drift_integrable hy hy)] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT length_pos] with c hc using (diss_truncated hy hc).symm

theorem form_real (hy : InV y) :
    (form y y).re = ‖second y‖ ^ 2 + 3 * ∫ z, diss y z ∂dx 0 R := by
  rw [form_split hy hy, Complex.add_re, (diss_eval hy).2]
  have he : (inner ℂ (second y) (second y)).re = ‖second y‖ ^ 2 :=
    by rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  rw [he, Complex.mul_re]
  norm_num
  ring

theorem form_coercive (hy : InV y) : ‖second y‖ ^ 2 ≤ (form y y).re := by
  rw [form_real hy]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg_of_ae
    ((dx_ae 0 R).mono fun _ hz => diss_nonneg y hz)))

end ThinFilm
