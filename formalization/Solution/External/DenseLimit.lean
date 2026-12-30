module

public import Mathlib

/-!
DenseTendsto section of openai/math, commit
231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0,
see references/openai-math/LICENSE.
Extracted from lean/OAI/Analysis/RCDHeat/StrongLimit.lean.
Only imports and the module wrapper changed.
-/

public section
namespace OAI
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal
namespace RegularPointCoordinates
open Metric

section DenseTendsto
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : Type*} {l : Filter α}

 theorem tendsto_contraction_of_denseRange {D : H → H} (hD : DenseRange D)
    {A : α → H →L[ℝ] H} {B : H →L[ℝ] H}
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hC : ∀ x, Tendsto (fun i => A i (D x)) l (𝓝 (B (D x)))) (x : H) :
    Tendsto (fun i => A i x) l (𝓝 (B x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hD x (ε/4) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (hC y) (ε/2) (by linarith)] with i hi
  have hc (C : H →L[ℝ] H) (hC : ‖C‖ ≤ 1) (v w : H) : dist (C v) (C w) ≤ dist v w := by
    simp only [dist_eq_norm, ← map_sub]
    simpa only [one_mul] using C.le_of_opNorm_le hC (v-w)
  calc
    dist (A i x) (B x) ≤ dist (A i x) (A i (D y)) +
        dist (A i (D y)) (B (D y)) + dist (B (D y)) (B x) := by
      grw [dist_triangle (A i x) (A i (D y)) (B x),
        dist_triangle (A i (D y)) (B (D y)) (B x)]
      ring_nf
      exact le_rfl
    _ ≤ dist x (D y) + dist (A i (D y)) (B (D y)) + dist (D y) x :=
      add_le_add (add_le_add (hc _ (hA i) _ _) le_rfl) (hc _ hB _ _)
    _ < ε := by
      rw [dist_comm (D y) x]
      linarith

end DenseTendsto

end RegularPointCoordinates
end OAI
