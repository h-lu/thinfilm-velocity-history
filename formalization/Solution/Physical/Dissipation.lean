module

public import Solution.Physical.Mass

/-! Divergent laboratory dissipation. Compare the truncated integral with
a positive multiple of the integral of H⁻¹ and then remove the cutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit.Physical
open Airy Modes Orbit

theorem diverges_of_lower {f : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn f (Ioc 0 R))
    (hp : 0 < C) (he : ∀ᶠ z in 𝓝[>] (0:ℝ), C * density z ≤ f z) :
    Tendsto (fun a => ∫ z in a..R, f z) (𝓝[>] 0) atTop := by
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨b,hb,hbr⟩ := (eventually_zone.and (Ioo_mem_nhdsGT (show 0 < r from hr))).exists
  have hi (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) : IntervalIntegrable f volume a b :=
    (hc.mono (Icc_subset_Ioc ha hb)).intervalIntegrable_of_Icc hab
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _
    (∫ z in b..R, f z) ((divergent hb).const_mul_atTop hp))
  filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
  have h₁ := hi a b ha.1 ha.2.le hb.right.2
  have h₂ := hi b R hb.1 hb.right.2 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,← integral_dx ha.2.le,
    ← intervalIntegral.integral_const_mul]
  apply add_le_add_left
  apply intervalIntegral.integral_mono_on ha.2.le _ h₁
  · exact fun _ hz => hs (Icc_subset_Ioo ha.1 hbr.2 hz)
  exact (continuousOn_const.mul (density_cts.mono
    (Icc_subset_Ioc ha.1 hb.right.2))).intervalIntegrable_of_Icc ha.2.le

theorem point_lower {v q h H : ℝ} (hv : 0 < v) (hh : 0 < h) (hu : h ≤ 2*H)
    (hq : |q/h| < v/2) : (v^2/8) * H⁻¹ ≤ (q+v*h)^2 / h^3 := by
  have hH : 0 < H := by linarith
  have he : v/2 ≤ q/h+v := by linarith [(abs_lt.mp hq).1]
  calc
    _ = (v/2)^2 / (2*H) := by field_simp; ring
    _ ≤ (q/h+v)^2 / h := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) he 2)
      hh hu
    _ = _ := by field_simp

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {t : ℝ}
  (h : Physical hp u y)
include h

theorem dissipation (ht : t ∈ p.w.times) :
    Tendsto (fun a => ∫ z in a..R, (Qreal hp y t z + (1 + u t) * Hreal hp u y t z) ^ 2 /
      Hreal hp u y t z ^ 3) (𝓝[>] 0) atTop := by
  have hv := h.speed ht
  apply diverges_of_lower (C := (1+u t)^2/8) _ (by positivity)
  · have he := Metric.tendstoUniformlyOn_iff.mp h.toReady.boundary.2.2 _ (half_pos hv)
    filter_upwards [he,wet_eventually] with z hz hw
    have hx := Ioo_subset_Ioc_self hw
    have hh := hz _ ht
    rw [dist_comm,dist_eq_norm,h.toReady.velocity_eq ht hx,h.q_cast ht (Ioo_subset_Icc_self hw),
      h.ht_cast ht (Ioo_subset_Icc_self hw),← Complex.ofReal_div,Complex.norm_real,
      Real.norm_eq_abs] at hh
    rw [density_eq]
    exact point_lower hv (h.positive_height ht hx) (h.upper ht hx) hh
  have hc := (h.h_cts ht).mono Ioc_subset_Icc_self
  exact ((((q_cts hp y t).mono Ioc_subset_Icc_self).add
    (continuousOn_const.mul hc)).pow 2).div (hc.pow 3)
      fun _ hz => pow_ne_zero _ (h.positive_height ht hz).ne'

theorem balance : Balance p.w u (Hreal hp u y) (Qreal hp y) :=
  fun _ ht => ⟨fun _ hz => h.section_mass ht (Ioc_subset_Icc_self hz),
    h.total_mass ht,h.dissipation ht⟩

end ThinFilm.Implicit.Physical
