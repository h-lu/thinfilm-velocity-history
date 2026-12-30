module

public import Solution.Log.Curvature

/-! L² control of the test curvature by splitting at δ and at a fixed
point b. These are ordinary Lebesgue integrals, with no pivot weight. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy Modes

theorem inv_sq_int {a b : ℝ} (ha : 0 < a) :
    Integrable (fun z => 1/z^2) (dx a b) := by
  have hc : ContinuousOn (fun z => 1/z^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow _) fun _ hz =>
      pow_ne_zero _ (ha.trans_le hz.1).ne'
  exact (memLp_cts hc).integrable (by norm_num)

namespace LogTest

variable {a b δ : ℝ}

theorem int_curve (hd : 0 < δ) (ha : 0 < a) (hb : b ≤ R) :
    Integrable (fun z => curveT δ z^2) (dx a b) :=
  (memLp_cts ((curve_cts hd).mono (Icc_subset_Ioc ha hb))).integrable_sq

theorem curve_inner (h : Zone δ) :
    Integrable (fun z => curveT δ z^2) (dx 0 δ) ∧
      (∫ z, curveT δ z^2 ∂dx 0 δ) ≤ 3200 * K δ^4 / δ := by
  have hd := h.1
  obtain ⟨hi,he⟩ := dx_power_K h (show 4 ≤ 7 by decide)
  have hu : ∀ᵐ z ∂dx 0 δ, curveT δ z^2 ≤ (1600/δ^2) * K z^4 := by
    filter_upwards [dx_ae 0 δ] with z hz
    have hp := hz.1
    apply (curve_sq_small hd (h.2 _ (Ioo_subset_Ioc_self hz))).trans
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1600 * K z ^ 4)
      (pow_pos hd 2) (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left hp.le) 2)).trans_eq
    ring
  have hg := hi.const_mul (1600/δ^2)
  have hc : ContinuousOn (fun z => curveT δ z^2) (Ioo 0 δ) :=
    ((curve_cts hd).mono (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc le_rfl h.right.2))).pow 2
  have ht : Integrable (fun z => curveT δ z^2) (dx 0 δ) := by
    apply hg.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [hu] with z hz
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨ht,(integral_mono_ae ht hg hu).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1600/δ^2)).trans_eq ?_
  field_simp
  ring

theorem curve_middle (h : Zone b) (hd : δ ∈ Ioo 0 b) :
    (∫ z, curveT δ z^2 ∂dx δ b) ≤ 1600 * K δ^4 / δ := by
  have hp := hd.1
  have hg := (inv_sq_int (b := b) hp).const_mul (1600*K δ^4)
  refine (integral_mono_ae (int_curve hp hp h.right.2) hg ?_).trans ?_
  · filter_upwards [dx_ae δ b] with z hz
    have hs := h.part hp (Ioo_subset_Icc_self hz)
    refine (curve_sq_small hp hs).trans ?_
    rw [← div_eq_mul_one_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.kp.le (K_anti hp hs.unit.2 hz.1.le) 4) (by norm_num))
        (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hs.pos _)
        (pow_le_pow_left₀ hs.pos.le (le_add_of_nonneg_right hp.le) _))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (dx_inv_power hp hd.2.le)
    (by positivity : 0 ≤ 1600 * K δ^4)).trans_eq (by ring)

theorem curve_estimate (h : Zone b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo 0 b,
      Integrable (fun z => curveT δ z^2) (dx 0 R) ∧
      (∫ z, curveT δ z^2 ∂dx 0 R) ≤ C * K δ^4 / δ := by
  obtain ⟨M,hM,hb⟩ := curve_far h.size.film
  have hr := sub_pos.mpr h.size.film.2
  refine ⟨4800 + (R-b) * M^2, by positivity, fun δ hd => ?_⟩
  have hs := h.mono (Ioo_subset_Ioc_self hd)
  obtain ⟨hi,h₁⟩ := curve_inner hs
  have h₂ := curve_middle h hd
  have hm := dx_glue (Ioo_subset_Icc_self hd) hi (int_curve hd.1 hd.1 h.right.2)
  have hf := int_curve (b := R) hd.1 h.1 le_rfl
  have ht := dx_glue (Ioo_subset_Icc_self h.size.film) hm hf
  refine ⟨ht,?_⟩
  rw [← dx_split (Ioo_subset_Icc_self h.size.film) ht, ← dx_split (Ioo_subset_Icc_self hd) hm]
  have h₃ := dx_const_bound h.right.2 hf (C := M^2) (fun x hx => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb δ hd.1 x (Ioo_subset_Icc_self hx)) _)
  have hl : 1 ≤ K δ ^ 4 / δ := by
    rw [le_div_iff₀ hd.1, one_mul]
    exact hs.size.unit.2.le.trans (one_le_pow₀ hs.size.k1)
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (R-b)*M^2)
  simp only [mul_one] at hh
  exact (add_le_add (add_le_add h₁ h₂) (h₃.trans hh)).trans_eq (by ring)

end ThinFilm.LogTest
