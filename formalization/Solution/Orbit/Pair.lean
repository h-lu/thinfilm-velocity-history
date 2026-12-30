module

public import Solution.Orbit.Weights

/-! The anti-dual input as an absolutely convergent integral. Both its
small inner part and its remaining X pairing are explicit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Airy Modes

variable {t z : ℝ} {v : Profile}

def integrand (v : Profile) (z : ℝ) := conj (v z) / (H z : ℂ)^2

theorem point (hv : InV v) (hz : z ∈ Ioo 0 R) :
    ‖integrand v z‖ ≤ (z/H z)^2 * ‖second v‖ / √z := by
  have hx := hz.1
  have hp := wave_pos hz
  have hs := Real.sqrt_pos.mpr hx
  rw [integrand,norm_div,Complex.norm_conj,norm_pow,Complex.norm_of_nonneg hp.le]
  apply (div_le_div_of_nonneg_right (hv.bound (Ioo_subset_Icc_self hz))
    (sq_nonneg (H z))).trans_eq
  field_simp
  rw [Real.sq_sqrt hx.le]

theorem local_integrable (hv : InV v) {a b : ℝ} (ha : 0 < a) (hb : b ≤ R) :
    Integrable (integrand v) (dx a b) := by
  have h : ContinuousOn (integrand v) (Ioc 0 R) :=
    (Complex.continuous_conj.comp_continuousOn (hv.cts.mono Ioc_subset_Icc_self)).div
      ((wave_complex_cts.mono Ioc_subset_Icc_self).pow 2)
      (fun _ hx => pow_ne_zero _ (wave_complex_ne hx))
  exact (memLp_cts (h.mono (Icc_subset_Ioc ha hb))).integrable (by norm_num)

theorem cut_bound (hv : InV v) (ht : t ∈ Ioc 0 R) {C : ℝ}
    (hC : ∀ z ∈ Ioo 0 t, z/H z ≤ C) :
    Integrable (integrand v) (dx 0 t) ∧
      (∫ z, ‖integrand v z‖ ∂dx 0 t) ≤ 2 * (C^2 * ‖second v‖) * √t := by
  refine dry_sqrt_bound ht.1 (fun a ha => local_integrable hv ha.1 ht.2) (by positivity) ?_
  filter_upwards [dx_ae 0 t] with z hz
  have hzr := Ioo_subset_Ioo (le_refl 0) ht.2 hz
  refine (point hv hzr).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (Real.sqrt_nonneg _))
  exact pow_le_pow_left₀ (div_nonneg hz.1.le (wave_pos hzr).le) (hC _ hz) _

theorem total_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ v, InV v → Integrable (integrand v) (dx 0 R) ∧
      ‖wavePair v‖ ≤ C * ‖second v‖ := by
  obtain ⟨C,hC,h⟩ := wave_ratio_bound
  have hr := length_pos
  refine ⟨2*C^2*√R,by positivity,fun v hv => ?_⟩
  have he := cut_bound hv (right_mem_Ioc.mpr hr) fun z hz => h z (Ioo_subset_Icc_self hz)
  exact ⟨he.1,(norm_integral_le_integral_norm _).trans (he.2.trans_eq (by ring))⟩

theorem pair_int (hv : InV v) : Integrable (integrand v) (dx 0 R) :=
  (total_bound.choose_spec.2 _ hv).1

theorem far_pair (hv : InV v) (ht : 0 < t) :
    inner ℂ (inX v) (far t) = ∫ z, integrand v z ∂dx t R := by
  rw [far,inX_inner hv.memX (band_lp ht le_rfl (wave_continuous.mono Ioc_subset_Icc_self))]
  have he : (fun z => band t R H z * conj (v z) / (H z : ℂ)^3) =
      (Ioo t R).indicator (integrand v) := by
    funext z
    by_cases hz : z ∈ Ioo t R
    · have hn := wave_complex_ne (show z ∈ Ioc 0 R from ⟨ht.trans hz.1,hz.2.le⟩)
      simp only [band,indicator_of_mem hz,complexify,integrand]; field_simp
    simp [band,indicator_of_notMem hz]
  rw [he,integral_indicator measurableSet_Ioo,dx,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ht.le le_rfl)]
  rfl

theorem near (hv : InV v) (ht : Zone t) :
    ‖wavePair v - inner ℂ (inX v) (far t)‖ ≤ 8 * √t * ‖second v‖ := by
  have h : ∀ z ∈ Ioo 0 t, z/H z ≤ 2 := by
    intro z hz
    have hs := ht.2 z (Ioo_subset_Ioc_self hz)
    exact (div_le_iff₀ hs.hp).mpr ((le_mul_of_one_le_right hz.1.le hs.k1).trans hs.low)
  change ‖(∫ z, integrand v z ∂dx 0 R) - _‖ ≤ _
  rw [far_pair hv ht.1,← dx_split (Ioc_subset_Icc_self ht.right) (pair_int hv),
    add_sub_cancel_right]
  exact (norm_integral_le_integral_norm _).trans ((cut_bound hv ht.right h).2.trans_eq (by ring))

end ThinFilm.Orbit
