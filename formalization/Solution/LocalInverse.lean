module

public import Solution.Interpolation.Chart

/-! Proposition 6.1. One PDE branch and its trace serve all finite
sampling sets on the given window. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

/-- Proposition 6.1. The branch and its observation map are constructed along with the charts. -/
theorem local_inverse (p : Setting) (hp : p.Valid) :
    ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L ∧
      ∀ D : Finset ℝ, D.Nonempty → Delays p.w D → Interpolation A L D := by
  obtain ⟨b,hb⟩ := eventually_zone.exists
  refine ⟨branch hp,Edge.trace hp b,local_solution hp,Edge.edge_trace hp hb,?_⟩
  intro D _ hD
  obtain ⟨C⟩ := Chart.build hp hb hD
  exact C.interpolation

end ThinFilm
