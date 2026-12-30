module

public import Solution.Graph.Band

/-! Weighted interval estimates for variation of constants. For the
third cofactor we integrate a derivative majorant. This keeps enough
negative powers of K at the moving lower endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b x : ℝ} {u v : ℝ → ℝ}

theorem dx_compare (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ∀ z ∈ Icc a b, ∃ d, HasDerivAt v d z ∧ u z ≤ d) :
    (∫ z, u z ∂dx a b) ≤ v b - v a := by
  have hd (z : ℝ) (hz : z ∈ Icc a b) := (hv z hz).choose_spec
  rw [← integral_dx hab]
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := fun z => deriv v z) hab (fun z hz => (hd z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (hu.integrableOn_Icc) (fun z hz => by
      have h := hd z (Ioo_subset_Icc_self hz)
      rw [h.1.deriv]; exact h.2)

theorem dx_const_bound {C : ℝ} (hab : a ≤ b) (hu : Integrable u (dx a b))
    (h : ∀ x ∈ Ioo a b, u x ≤ C) :
    (∫ z, u z ∂dx a b) ≤ (b-a)*C := by
  have hi := integral_mono_ae hu (integrable_const C) ((dx_ae a b).mono h)
  rwa [integral_const, dx_real hab, smul_eq_mul] at hi

namespace Modes
open Airy

theorem Zone.part (h : Zone b) (ha : 0 < a) (hx : x ∈ Icc a b) : Size x :=
  h.2 x ⟨ha.trans_le hx.1,hx.2⟩

theorem Zone.sq_cts (h : Zone b) (ha : 0 < a) (hu : ContinuousOn u (Ioc 0 R)) :
    ContinuousOn (fun z => u z ^ 2 / H z ^ 3) (Icc a b) :=
  ((hu.mono (Icc_subset_Ioc ha h.size.film.2.le)).pow 2).div
    ((wave_continuous.mono (Icc_subset_Icc ha.le h.size.film.2.le)).pow 3)
    (fun _ hz => pow_ne_zero _ (h.part ha hz).hp.ne')

theorem Zone.i₁ (h : Zone b) (ha : 0 < a) (hab : a < b) :
    (∫ x, μ₁ x ^ 2 / H x ^ 3 ∂dx a b) ≤ (18 * b / K b)^2 := by
  have hb := h.size.pos
  have hk := h.size.kp
  have hi := (memLp_cts (h.sq_cts ha μ₁_cts)).integrable (by norm_num)
  refine (dx_const_bound (C := 288 * b / K b^2) hab.le hi ?_).trans ?_
  · intro x hx
    have hs := h.part ha (Ioo_subset_Icc_self hx)
    apply hs.w₁.trans
    have he := pow_le_pow_left₀ hk.le (K_anti hs.pos h.size.unit.2 hx.2.le) 2
    have hK : K b ^ 2 ≤ K x ^ 5 := he.trans (pow_le_pow_right₀ hs.k1 (by decide))
    refine (div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 288) hs.pos.le)
      (pow_pos hk 2) hK).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le (by norm_num)) (by positivity)
  calc
    _ ≤ b * (288 * b / K b^2) := mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) (by positivity)
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg b]

theorem Zone.i₂ (h : Zone b) (ha : 0 < a) (hab : a < b) :
    (∫ x, ψ x ^ 2 / H x ^ 3 ∂dx a b) ≤ (12 * K a ^ 2)^2 := by
  refine (dx_compare (v := fun x => -128 * (K x)^4) hab.le (h.sq_cts ha ψ_cts) ?_).trans ?_
  · intro x hx
    have hs := h.part ha hx
    refine ⟨512 * (K x / x), ?_, hs.w₂⟩
    have hk := hs.kp
    have hx' := hs.pos
    apply (((K_deriv hs.unit).pow 4).const_mul (-128)).congr_deriv
    push_cast
    field_simp
    ring
  nlinarith [sq_nonneg (K a ^ 2), sq_nonneg (K b ^ 2)]

private theorem negative_barrier (h : Size x) :
    ∃ d, HasDerivAt (fun t => -128 / (t^2 * K t ^ 2)) d x ∧
      128 / (x ^ 3 * K x ^ 5) ≤ d := by
  have hz := h.pos
  have hk := h.kp
  have hd := (hasDerivAt_const x (-128:ℝ)).div
    ((hasDerivAt_pow 2 x).mul ((K_deriv h.unit).pow 2))
    (show x^2 * K x^2 ≠ 0 by positivity)
  refine ⟨_, hd, ?_⟩
  norm_num [Pi.pow_apply, Pi.mul_apply]
  field_simp
  linarith [h.k3]

theorem Zone.i₃ (h : Zone b) (ha : 0 < a) (hab : a < b) :
    (∫ x, μ₃ x ^ 2 / H x ^ 3 ∂dx a b) ≤ (12 / (a * K a))^2 := by
  refine (dx_compare (v := fun x => -128 / (x^2*K x^2)) hab.le (h.sq_cts ha μ₃_cts) ?_).trans ?_
  · intro x hx
    have hs := h.part ha hx
    obtain ⟨d,hd,he⟩ := negative_barrier hs
    exact ⟨d,hd,hs.w₃.trans he⟩
  have hk := (h.2 _ ⟨ha,hab.le⟩).kp
  apply le_trans (b := -(-128 / (a ^ 2 * K a ^ 2)))
  · rw [sub_eq_add_neg]
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [← neg_div, neg_neg, div_pow, mul_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end ThinFilm.Modes
