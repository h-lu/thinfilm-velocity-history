module

public import Solution.Domain.Converse

/-! The closed form and its part in the singular pivot, §2.2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace ThinFilm

/-- §2.2. Pivot embedding, coercivity, graph identification and invertibility.
Lean conjugates the first argument of the inner product, so the test is first. -/
theorem form_domain :
    (∃ C : ℝ, 0 < C ∧ ∀ y, InV y → MemLp y 2 weight ∧ ‖inX y‖ ≤ C * ‖second y‖) ∧
    Dense (inX '' {y | InV y}) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y v, InV y → InV v → ‖form y v‖ ≤ C * ‖second y‖ * ‖second v‖) ∧
    (∀ y v, InV y → InV v →
      IntegrableOn (fun z => dz 2 y z * conj (dz 2 v z)) (Ioo 0 R) ∧
      IntegrableOn (fun z => dz 1 y z * conj (v z) / (H z : ℂ) ^ 3) (Ioo 0 R)) ∧
    (∀ y, InV y →
      IntegrableOn (fun z => dz 1 H z * ‖y z‖ ^ 2 / H z ^ 4) (Ioo 0 R) ∧
      (form y y).re = ‖second y‖ ^ 2 +
        3 * (∫ z in Ioo 0 R, dz 1 H z * ‖y z‖ ^ 2 / H z ^ 4) ∧
      ‖second y‖ ^ 2 ≤ (form y y).re) ∧
    (∀ y f, (InV y ∧ ∀ v, InV v → form y v = inner ℂ (inX v) f) ↔
      InD y ∧ B y = f) ∧
    ∀ f : X, ∃ y, InD y ∧ B y = f ∧ ∀ v, InD v → B v = f → EqOn v y (Icc 0 R) := by
  exact ⟨pivot_bound, pivot_dense, form_bound,
    fun _ _ hy hv => ⟨curvature_integrable hy hv, drift_integrable hy hv⟩,
    fun _ hy => ⟨(diss_eval hy).1, form_real hy, form_coercive hy⟩,
    weak_domain, inverse_exists⟩

end ThinFilm
