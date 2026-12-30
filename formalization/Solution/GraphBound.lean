module

public import Solution.Graph.Coefficients

/-! The graph estimate of Lemma 2.1 on the whole translating interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

theorem Modes.near_bound {b z : ℝ} {y : Profile} (hy : InD y) (h : Zone b)
    (hz : z ∈ Ioo 0 b) :
    ‖dz 1 y z‖ ≤ (36 + cost h) * z * ‖B y‖ := by
  have ht := h.mono (Ioo_subset_Ioc_self hz)
  have hk := ht.size.kp
  refine (reconstruct_bound y ht.right).trans ?_
  rw [add_assoc]
  refine (add_le_add (mul_le_mul ht.size.φ₁_bound (A₁_bound hy ht) (norm_nonneg _)
    (by positivity)) (modes₂₃ hy h hz)).trans_eq ?_
  field_simp
  ring

/-- Lemma 2.1, with one bound independent of the point and graph-domain element. -/
theorem graph_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ∀ z ∈ Ioc 0 R, ‖dz 1 y z‖ / z ≤ C * ‖B y‖ := by
  obtain ⟨b,hb⟩ := Modes.eventually_zone.exists
  have hp := Modes.cost_pos hb
  have hb' := hb.1
  refine ⟨max (36 + Modes.cost hb) (√R * ‖weakInverse‖ / b), lt_max_of_lt_left
    (by positivity), fun y hy z hz => ?_⟩
  rcases lt_or_ge z b with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [div_le_iff₀ hz.1, mul_right_comm]
    exact Modes.near_bound hy hb ⟨hz.1,h⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    rw [div_mul_eq_mul_div, mul_assoc]
    apply (div_le_div_of_nonneg_left (norm_nonneg _) hb' h).trans
    exact div_le_div_of_nonneg_right ((hy.1.slope_sup (Ioc_subset_Icc_self hz)).trans
      (mul_le_mul_of_nonneg_left hy.bound (Real.sqrt_nonneg _))) hb'.le

/-- A single constant for use in multilinear estimates. -/
def graphConstant := Classical.choose graph_bound

theorem graphConstant_pos : 0 < graphConstant := (Classical.choose_spec graph_bound).1

theorem InD.graph_est {z : ℝ} {y : Profile} (hy : InD y) (hz : z ∈ Ioc 0 R) :
    ‖dz 1 y z‖ ≤ graphConstant * ‖B y‖ * z :=
  (div_le_iff₀ hz.1).mp ((Classical.choose_spec graph_bound).2 y hy z hz)

end ThinFilm
