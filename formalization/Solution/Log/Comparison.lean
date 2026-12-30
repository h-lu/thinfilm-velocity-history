module

public import Solution.Log.Scale

/-! Quantitative comparison for any functional with the local representation
of the linear trace. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.LogTest
open Airy Modes

variable {t b δ : ℝ} {ℓ : V →L[ℂ] ℂ} {J : Field}

theorem compare_trace (hl : LinearTrace ℓ) :
    ∃ (b D A E P : ℝ), Zone b ∧ 0 ≤ D ∧ 0 < A ∧ 0 < E ∧ 0 < P ∧
    ∀ δ ∈ Ioo 0 b, InV (test δ) ∧ ‖second (test δ)‖ ≤ P*K δ^2/√δ ∧
      ∀ y, InV y → ‖ℓ (inV y) - inner ℂ (inX (test δ)) (inX y)‖ ≤
        D*‖inX y‖ + A*√δ/K δ*‖second y‖ + E*√(K δ)*‖inX y‖ := by
  obtain ⟨b,⟨_,u,A,hA,hu⟩,h⟩ := (hl.2.and eventually_zone).exists
  obtain ⟨E,hE,he⟩ := error_norm h
  obtain ⟨P,hP,hp⟩ := test_bound h
  refine ⟨b,‖u‖,A,E,P,h,norm_nonneg _,hA,hE,hP,fun δ hd => ?_⟩
  have ht := hp δ hd
  refine ⟨ht.1,ht.2,fun y hy => ?_⟩
  obtain ⟨hi,hy',hb⟩ := hu y hy
  have hsplit := dx_split (Ioo_subset_Icc_self hd) (show Integrable (traceIntegrand y)
      (dx 0 b) from hi)
  have hc : inner ℂ (inX (band δ b ψ)) (inX y) =
      ∫ z, traceIntegrand y z ∂dx δ b := by
    rw [band_pair hd.1 h.right.2 ψ_cts hy.memX]
    simp only [traceIntegrand, mul_div_assoc]
  have ht' : ℓ (inV y) - inner ℂ (inX (test δ)) (inX y) =
      u (inX y) + (∫ z, traceIntegrand y z ∂dx 0 δ) -
      inner ℂ (inX (test δ) - inX (band δ b ψ)) (inX y) := by
    change ℓ (inV y) = u _ + (∫ z, traceIntegrand y z ∂dx 0 b) at hy'
    rw [hy',← hsplit,inner_sub_left,hc]
    abel
  rw [ht']
  apply norm_sub_le_of_le
  · exact (norm_add_le _ _).trans (add_le_add (u.le_opNorm _)
      ((norm_integral_le_integral_norm _).trans (hb δ hd)))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (he δ hd ht.1) (norm_nonneg _))

theorem orbit_comparison (hl : LinearTrace ℓ) (hj : OrbitBound J)
    (hv : ∀ t > 0, InV (J t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖ℓ (inV (J t)) - (mass (splitAt t) : ℂ)‖ ≤ C * scale t := by
  obtain ⟨b,D,A,E,P,hb,hD,hA,hE,hP,h⟩ := compare_trace hl
  obtain ⟨C,hC,hj⟩ := hj
  refine ⟨D*C+2*A*C+E*C+C*P,by positivity,?_⟩
  filter_upwards [eventually_size, small hb.1,hj] with t ht hd ho
  have hs := hb.2 _ (Ioo_subset_Ioc_self hd)
  have hn := h _ hd
  have ht' := ht.pos
  have hk := ht.kp
  have hdk := hs.kp
  have hx := (le_add_of_nonneg_right (by positivity)).trans ho.1
  have hy := (le_add_of_nonneg_left (norm_nonneg _)).trans ho.1
  have h₁ := hn.2.2 _ (hv _ ht')
  have h₂ := ho.2 _ hn.1
  rw [test_pair hd.1] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (inX (test (splitAt t))) (pivot J t)) _).trans
  apply (add_le_add h₁ h₂).trans
  rw [add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left (scale_ge ht) hC.le)) hD
  · rw [root ht]
    calc
      _ = A*scale t/K (splitAt t) * (√t * ‖second (J t)‖) := by ring
      _ ≤ A*scale t/K (splitAt t) * (C*(2*K (splitAt t))) :=
        mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left
          (klarge ht hs) hC.le)) (by have := scale_pos ht; positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ E * √(K t) * (C * K t) := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ksmall ht hs)) hE.le) hx
        (norm_nonneg _) (by positivity)
      _ = _ := by unfold scale; ring
  · calc
      _ ≤ C * √t * K t * (P * K (splitAt t)^2 / √(splitAt t)) :=
        mul_le_mul_of_nonneg_left hn.2.1 (by positivity)
      _ = C * P * (√t * K t * (K (splitAt t)^2 / √(splitAt t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (root_ratio ht hs) (by positivity)

end ThinFilm.LogTest
