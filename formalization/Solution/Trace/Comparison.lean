module

public import Solution.GraphBound

/-! Absolute integral estimates for local sources, including improper
integrals at the dry edge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b L : ℝ} {u : Profile} {v G : ℝ → ℝ}

theorem dx_norm_compare (hab : a ≤ b) (hu : Integrable u (dx a b))
    (hm : ∀ᵐ z ∂dx a b, ‖u z‖ ≤ v z) (hv : ContinuousOn v (Icc a b))
    (hG : ∀ z ∈ Icc a b, ∃ d, HasDerivAt G d z ∧ v z ≤ d) :
    (∫ z, ‖u z‖ ∂dx a b) ≤ G b - G a :=
  (integral_mono_ae hu.norm ((memLp_cts hv).integrable (by norm_num)) hm).trans
    (dx_compare hab hv hG)

theorem dry_norm_compare (hb : 0 < b) (hu : ∀ a ∈ Ioo 0 b, Integrable u (dx a b))
    (hm : ∀ᵐ z ∂dx 0 b, ‖u z‖ ≤ v z) (hv : ContinuousOn v (Ioc 0 b))
    (hG : ∀ z ∈ Ioc 0 b, ∃ d, HasDerivAt G d z ∧ v z ≤ d)
    (hn : ∀ z ∈ Ioc 0 b, 0 ≤ G z) :
    Integrable u (dx 0 b) ∧ (∫ z, ‖u z‖ ∂dx 0 b) ≤ G b := by
  have he : ∀ᶠ a in 𝓝[>] 0, (∫ z, ‖u z‖ ∂dx a b) ≤ G b := by
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact (dx_norm_compare ha.2.le (hu _ ha) (hm.filter_mono (ae_mono (dx_le ha.1.le le_rfl)))
      (hv.mono (Icc_subset_Ioc ha.1 le_rfl))
      (fun _ hz => hG _ (Icc_subset_Ioc ha.1 le_rfl hz))).trans
        (sub_le_self _ (hn _ (Ioo_subset_Ioc_self ha)))
  have hi := dx_bounded hb (fun _ ha => (hu _ ha).norm) (fun _ _ => norm_nonneg _) he
  have hm' : AEStronglyMeasurable u (dx 0 b) := by
    rw [dx, show Ioo 0 b = ⋃ a : {a : ℚ // (a : ℝ) ∈ Ioo 0 b}, Ioo (a.val : ℝ) b from by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx.1
        exact ⟨⟨q, hq, hq'.trans hx.2⟩, hq',hx.2⟩
      · rintro ⟨q,hq,hx⟩
        exact ⟨q.property.1.trans hq,hx⟩]
    exact aestronglyMeasurable_iUnion_iff.mpr fun q => (hu _ q.property).aestronglyMeasurable
  exact ⟨(integrable_norm_iff hm').mp hi, le_of_tendsto (dx_limit hb hi) he⟩

theorem dry_sqrt_bound (hb : 0 < b) (hu : ∀ a ∈ Ioo 0 b, Integrable u (dx a b))
    (hL : 0 ≤ L) (hm : ∀ᵐ z ∂dx 0 b, ‖u z‖ ≤ L / √z) :
    Integrable u (dx 0 b) ∧ (∫ z, ‖u z‖ ∂dx 0 b) ≤ 2 * L * √b := by
  apply dry_norm_compare (G := fun z => 2 * L * √z) hb hu hm
  · exact continuousOn_const.div continuousOn_id.sqrt
      fun _ hz => (Real.sqrt_pos.mpr hz.1).ne'
  · intro z hz
    refine ⟨L / √z, ?_, le_rfl⟩
    apply ((Real.hasDerivAt_sqrt hz.1.ne').const_mul (2*L)).congr_deriv
    ring
  · intro z _
    positivity

theorem K_pow_deriv (n : ℕ) (hx : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => K z ^ n) (-((n:ℝ)*K a^n) / (a*K a^3)) a := by
  have hk := K_pos hx
  have hz := hx.1
  apply ((K_deriv hx).pow n).congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ (K a) n]
    field_simp

theorem K_inv_deriv (hx : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => (K z)⁻¹) (1 / (a*K a^4)) a := by
  apply ((K_deriv hx).inv (K_pos hx).ne').congr_deriv
  ring

end ThinFilm
