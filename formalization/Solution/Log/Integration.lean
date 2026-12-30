module

public import Solution.LinearTrace

/-! Elementary integrals used for quantitative comparison of the trace
and the singular input. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

variable {a b c : ℝ} {n : ℕ}

theorem dx_glue {F : Type} [NormedAddCommGroup F] {g : ℝ → F}
    (hc : c ∈ Icc a b) (hl : Integrable g (dx a c)) (hr : Integrable g (dx c b)) :
    Integrable g (dx a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (hc.1.trans hc.2)).mp
    ((dx_interval hc.1 hl).trans (dx_interval hc.2 hr))

theorem dx_power_K (h : Zone b) (hn : n ≤ 7) :
    Integrable (fun z => K z^n) (dx 0 b) ∧ (∫ z, K z^n ∂dx 0 b) ≤ 2*b*K b^n := by
  have hc (a : ℝ) (ha : a ∈ Ioo 0 b) :=
    (h.K_cts.pow n).mono (Icc_subset_Ioc ha.1 le_rfl)
  have hu : ∀ᶠ a in 𝓝[>] 0, (∫ z, K z^n ∂dx a b) ≤ 2*b*K b^n := by
    filter_upwards [Ioo_mem_nhdsGT h.1] with a ha
    apply (dx_compare (v := fun z => 2*z*K z^n) ha.2.le (hc a ha) ?_).trans
    · have hk := (h.2 a (Ioo_subset_Ioc_self ha)).kp
      have hx := ha.1
      exact sub_le_self _ (by positivity)
    · intro z hz
      have hs := h.part ha.1 hz
      have hk := hs.kp
      have hx := hs.pos
      have hd := ((hasDerivAt_id' z).const_mul 2).mul (K_pow_deriv n hs.unit)
      refine ⟨2*K z^n * (K z^3 - n) / K z^3, hd.congr_deriv ?_, ?_⟩
      · field_simp
        ring
      rw [le_div_iff₀ (by positivity)]
      have h7 : (n:ℝ) ≤ 7 := by exact_mod_cast hn
      have he : K z^3 ≤ 2*(K z^3-n) := by linarith [hs.k3]
      rw [Pi.pow_apply]
      linarith [mul_le_mul_of_nonneg_left he (pow_nonneg hk.le n)]
  have hi := dx_bounded h.1 (fun a ha => (memLp_cts (hc a ha)).integrable (by norm_num))
    (fun _ hx => pow_nonneg (h.2 _ (Ioo_subset_Ioc_self hx)).kp.le n) hu
  exact ⟨hi,le_of_tendsto (dx_limit h.1 hi) hu⟩

theorem dx_K (h : Zone b) :
    Integrable K (dx 0 b) ∧ (∫ z, K z ∂dx 0 b) ≤ 2*b*K b := by
  simpa only [pow_one] using dx_power_K h (show 1 ≤ 7 by decide)

theorem dx_invK4 (h : Zone b) :
    Integrable (fun z => 1/(z*K z^4)) (dx 0 b) ∧
      (∫ z, 1/(z*K z^4) ∂dx 0 b) = (K b)⁻¹ := by
  have hc : ContinuousOn (fun z => 1/(z*K z^4)) (Ioc 0 b) :=
    continuousOn_const.div (continuousOn_id.mul (h.K_cts.pow _)) fun _ hx =>
      mul_ne_zero hx.1.ne' (pow_ne_zero _ (h.K_ne hx))
  have hi (a : ℝ) (ha : a ∈ Ioo 0 b) :=
    (memLp_cts (hc.mono (Icc_subset_Ioc ha.1 le_rfl))).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply dx_of_limit h.1 hi
  · intro x hx
    have h₁ := hx.1
    positivity
  have ht := K_top.inv_tendsto_atTop.const_sub ((K b)⁻¹)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT h.1] with a ha
  rw [← integral_dx ha.2.le]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (K x)⁻¹) _ (dx_interval ha.2.le (hi a ha))
  rw [uIcc_of_le ha.2.le]
  exact fun _ hx => K_inv_deriv (h.part ha.1 hx).unit

theorem dx_inv_power (ha : 0 < a) (hab : a ≤ b) :
    (∫ z, 1/z^2 ∂dx a b) ≤ 1/a := by
  have hc : ContinuousOn (fun z => 1/z^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow _) fun _ hz =>
      pow_ne_zero _ (ha.trans_le hz.1).ne'
  refine (dx_compare (v := fun x => -x⁻¹) hab hc ?_).trans ?_
  · intro x hx
    refine ⟨1/x^2, ?_, le_rfl⟩
    apply ((hasDerivAt_id' x).inv (ha.trans_le hx.1).ne').neg.congr_deriv
    ring
  rw [sub_neg_eq_add, one_div]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (inv_nonneg.mpr (ha.le.trans hab)))

end ThinFilm
