module

public import Solution.Orbit.Time

/-! Recover the initial anti-dual value through the continuous injective
embedding of V. The comparison of increments is made in the V norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Sector

theorem right_limit_bound {F : Type} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℝ → F} {μ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw : Tendsto μ (𝓝[>] 0) (𝓝 0))
    (hi : ∀ t ∈ Ioo 0 b, ∀ a ∈ Ioo 0 t, ‖f t - f a‖ ≤ μ t) :
    ∃ x, Tendsto f (𝓝[>] 0) (𝓝 x) ∧ ∀ t ∈ Ioo 0 b, ‖f t - x‖ ≤ μ t := by
  have hc : Cauchy (map f (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let T := {t | t ∈ Ioo 0 b ∧ μ t < ε}
    have hm : T ∈ 𝓝[>] 0 := inter_mem (Ioo_mem_nhdsGT hb) (hw.eventually_lt_const hε)
    refine ⟨f '' T,image_mem_map hm,?_⟩
    rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩ _ ⟨t,⟨ht,ht'⟩,rfl⟩
    rcases lt_trichotomy s t with h|rfl|h
    · rw [dist_comm,dist_eq_norm]
      exact (hi t ht s ⟨hs.1,h⟩).trans_lt ht'
    · simpa only [dist_self] using hε
    · rw [dist_eq_norm]
      exact (hi s hs t ⟨ht.1,h⟩).trans_lt hs'
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨x,hx,fun t ht => le_of_tendsto (hx.const_sub _).norm ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact hi _ ht _ hs

namespace Orbit
open Modes
variable {b C : ℝ}

theorem increments (h : Zone b) (hc : 0 < C)
    (hu : ∀ t ∈ Ioo 0 b, √t * ‖second (J t)‖ ≤ C*K t) :
    ∀ t ∈ Ioo 0 b, ∀ a ∈ Ioo 0 t, ‖smoothSeed t - smoothSeed a‖ ≤ modulus C t := by
  intro t ht a ha
  have hv : Icc a t ⊆ Ioo 0 b := Icc_subset_Ioo ha.1 ht.2
  have he (s : ℝ) (hs : s ∈ Icc a t) := h.2 s (Ioo_subset_Ioc_self (hv hs))
  have h0 : ‖smoothSeed a - smoothSeed a‖ ≤ modulus C a := by
    have hk := (he a (left_mem_Icc.mpr ha.2.le)).kp
    rw [sub_self,norm_zero]
    unfold modulus; positivity
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => smoothSeed s - smoothSeed a) (f' := fun s => -(inV (J s)))
    (B := modulus C) (B' := slope C) _ _ h0 _ _ _ (right_mem_Icc.mpr ha.2.le)
  · exact fun s hs => ((seed_has (hv hs).1).sub_const _).continuousAt.continuousWithinAt
  · exact fun s hs => ((seed_has (hv (Ico_subset_Icc_self hs)).1).sub_const _).hasDerivWithinAt
  · exact fun s hs => (modulus_d (he _ hs) _).continuousAt.continuousWithinAt
  · exact fun s hs => (modulus_d (he _ (Ico_subset_Icc_self hs)) _).hasDerivWithinAt
  · intro s hs
    have hs' := hv (Ico_subset_Icc_self hs)
    rw [norm_neg,(double hs'.1).1.1.norm]
    exact ((le_div_iff₀ (Real.sqrt_pos.mpr hs'.1)).mpr
      (by rw [mul_comm]; exact hu _ hs')).trans (slope_ge (he _ (Ico_subset_Icc_self hs)) hc.le)

theorem seed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖smoothSeed t - stationary‖ ≤ C * √t * K t := by
  obtain ⟨C,hC,hu⟩ := slice_norm
  obtain ⟨d,hd,h⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hu
  obtain ⟨b,hb,hb'⟩ := (eventually_zone.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hd))).exists
  have he := increments hb hC (fun _ ht => h (Ioo_subset_Ioo le_rfl hb'.2.le ht))
  obtain ⟨x,hx,hbnd⟩ := right_limit_bound hb.1 (modulus_lim C) he
  have heq : x = stationary := by
    apply embedding_injective
    apply tendsto_nhds_unique (f := fun t => S t seed) (l := 𝓝[>] 0) _
      ((strong_zero seed).mono_left nhdsWithin_le_nhds)
    apply ((embedding.continuous.tendsto _).comp hx).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact seed_pivot ht
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb.1] with t ht
  rw [← heq,mul_assoc]
  exact hbnd _ ht

end Orbit
end ThinFilm
