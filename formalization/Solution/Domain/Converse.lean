module

public import Solution.Domain.Recover

/-! Density of tests that vanish near the dry edge. A vector orthogonal
to all of them has curvature proportional to R-z on every truncated
interval. These constants agree, and the endpoint moment then kills
the vector. This proves the converse without imposing additional decay
on any derivative of a graph-domain element. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b : ℝ} {k : V} {y v : Profile} {f : X}

theorem Vcurvature_inner (v k : V) :
    inner ℂ v k = ∫ z, k.val z * conj (v.val z) ∂dx 0 R := by
  have he := square_inner (Lp.memLp v.val) (Lp.memLp k.val)
  rw [square_repr, square_repr] at he
  exact he

theorem annihilator_truncated
    (h : ∀ a ∈ Ioo 0 R, ∀ v, InV v → VanishesTo a v → inner ℂ (inV v) k = 0)
    (ha : a ∈ Ioo 0 R) :
    ∃ s : ℂ, (k.val : Profile) =ᵐ[dx a R] s • arm R := by
  apply moment_orthogonal ((Lp.memLp k.val).mono_measure (dx_le ha.1.le le_rfl)) (arm_mem a R)
  intro p hp he
  obtain ⟨v,hv,h₀,hp'⟩ := test_of_curvature ha hp he
  have hk := h a ha v hv h₀
  rw [Vcurvature_inner, hv.val] at hk
  have hi : Integrable (fun z => k.val z * conj ((second v) z)) (dx 0 R) :=
    (Lp.memLp k.val).integrable_mul (Lp.memLp (second v)).star
  rw [← dx_split (Ioo_subset_Icc_self ha) hi] at hk
  have hz : (∫ z, k.val z * conj ((second v) z) ∂dx 0 a) = 0 := by
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := dx 0 a)]
    apply integral_congr_ae
    filter_upwards [hv.second_ae.filter_mono (ae_mono (dx_le le_rfl ha.2.le)), h₀.2.2]
      with z hz hz'
    simp only [hz, hz', Pi.zero_apply, map_zero, mul_zero]
  rw [hz, zero_add] at hk
  refine Eq.trans ?_ hk
  apply integral_congr_ae
  filter_upwards [hv.second_ae.filter_mono (ae_mono (dx_le ha.1.le le_rfl)), hp'] with z hz hz'
  rw [hz, hz']

theorem arm_overlap {p : Profile} {s t : ℂ} (ha : a ∈ Ioo 0 R) (hb : b ∈ Ioo 0 R)
    (hs : p =ᵐ[dx a R] s • arm R) (ht : p =ᵐ[dx b R] t • arm R) : s = t := by
  have h := max_lt ha.2 hb.2
  have he := (hs.symm.filter_mono (ae_mono (dx_le (le_max_left a b) (le_refl R)))).trans
    (ht.filter_mono (ae_mono (dx_le (le_max_right a b) (le_refl R))))
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr h
  have hxt := eqOn_of_dx_eq h (continuousOn_const.smul (arm_cts R).continuousOn)
    (continuousOn_const.smul (arm_cts R).continuousOn) he (Ioo_subset_Icc_self hx)
  have hne : arm R x ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hx.2.ne')
  exact mul_right_cancel₀ hne hxt

theorem tests_total
    (h : ∀ a ∈ Ioo 0 R, ∀ v, InV v → VanishesTo a v → inner ℂ (inV v) k = 0) :
    k = 0 := by
  obtain ⟨a,ha⟩ := nonempty_Ioo.mpr length_pos
  obtain ⟨s,hs⟩ := annihilator_truncated h ha
  have he : (k.val : Profile) =ᵐ[dx 0 R] s • arm R := by
    apply dx_local_ae
    intro b hb
    obtain ⟨t,ht⟩ := annihilator_truncated h hb
    rw [arm_overlap ha hb hs ht]
    exact ht
  have hm : (∫ z, k.val z * conj (arm R z) ∂dx 0 R) = 0 :=
    (endpoint_moment length_pos.le (Lp.memLp k.val)).symm.trans (profileV_in k).2.2.2
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [Vcurvature_inner]
  calc
    _ = ∫ z, conj s * (k.val z * conj (arm R z)) ∂dx 0 R := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    _ = 0 := by rw [integral_const_mul, hm, mul_zero]

theorem InD.weak (hy : InD y) (hB : B y = f) : Weak y f := by
  rw [weak_iff hy.1]
  apply sub_eq_zero.mp
  apply tests_total
  intro a ha v hv h₀
  rw [inner_sub_right, formOp_apply hy.1 hv, ContinuousLinearMap.adjoint_inner_right,
    hv.embedding, hy.test hB ha hv h₀, sub_self]

theorem weak_domain (y : Profile) (f : X) : Weak y f ↔ InD y ∧ B y = f :=
  ⟨fun h => h.strong, fun h => h.1.weak h.2⟩

theorem InD.coord (hy : InD y) : inV y = weakInverse (B y) :=
  (hy.weak rfl).coord

theorem InD.unique (hy : InD y) (hv : InD v) (h : B y = B v) : EqOn y v (Icc 0 R) :=
  (hy.weak h).unique (hv.weak rfl)

theorem InD.bound (hy : InD y) : ‖second y‖ ≤ ‖weakInverse‖ * ‖B y‖ :=
  (hy.weak rfl).bound

theorem inverse_exists (f : X) :
    ∃ y, InD y ∧ B y = f ∧ ∀ v, InD v → B v = f → EqOn v y (Icc 0 R) := by
  have h := weak_solve f
  have hd := h.strong
  exact ⟨_, hd.1, hd.2, fun _ hv he => (hv.weak he).unique h⟩

end ThinFilm
