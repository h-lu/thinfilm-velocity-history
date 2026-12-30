module

public import Solution.Observations.Relative

/-! Corollary 6.2. The finite-dimensional slice has zero displacement.
Its domain is restricted using relative continuity in the real history
space, while the common compact support is fixed before δ and k. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

/-- Corollary 6.2. Any continuous observation on a relative neighborhood of zero.
The common value and the separating delay are free. The delays are strictly positive.
Smallness is simultaneous in U and in any prescribed finite set of smooth seminorms. -/
theorem continuous_observations (p : Setting) (hp : p.Valid) (m : ℕ) (hm : 1 ≤ m)
    (Ω : Set (U p)) (hΩ : Ω ⊆ realPart p) (hneigh : Ω ∈ 𝓝[realPart p] 0)
    (M : U p → (Fin m → ℝ)) (hM : ContinuousOn M Ω)
    (D : Finset ℝ) (hcard : D.card = m + 1)
    (hD : ∀ d ∈ D, d ∈ Ioo 0 (p.w.τ - p.w.T)) :
    Reference ∧ ∃ (A : Branch p) (L : TraceMap p) (F : Set ℝ),
      LocalSolution A ∧ EdgeTrace A L ∧ IsCompact F ∧ F ⊆ Ioo p.w.a p.w.b ∧
      ∀ δ > 0, ∀ k : ℕ, ∃ u v : ℝ → ℝ,
        Run A L F u ∧ Run A L F v ∧ (∃ t ∈ Ioo p.w.a p.w.b, u t ≠ v t) ∧
        control p (complexify u) ∈ Ω ∧ control p (complexify v) ∈ Ω ∧
        ‖control p (complexify u)‖ < δ ∧ ‖control p (complexify v)‖ < δ ∧
        CkSmall u k δ ∧ CkSmall v k δ ∧
        M (control p (complexify u)) = M (control p (complexify v)) ∧
        (∃ z ∈ Ioo 0 R, difference A u v z ≠ 0) ∧
        ∃ d ∈ D, reading L u (p.w.T + d) ≠ reading L v (p.w.T + d) := by
  -- The sphere argument needs just m < m+1. All realized controls already
  -- lie in the real subspace, so only the relative neighborhood is used.
  clear hm hΩ
  obtain ⟨b,hb⟩ := eventually_zone.exists
  have hd : Delays p.w D := fun d he => Ioo_subset_Ico_self (hD d he)
  obtain ⟨C⟩ := Chart.build hp hb hd
  refine ⟨Airy.reference,branch hp,Edge.trace hp b,C.family.F,local_solution hp,
    Edge.edge_trace hp hb,C.family.compact,C.family.inside,?_⟩
  intro δ hδ k
  obtain ⟨y,hy,z,hz,hy₀,hz₀,he,d,hne⟩ :=
    sample_pair hcard (C.allowed_nhds hneigh k hδ) (C.observed hM)
  have hu := C.run hb hy.1 hy₀
  have hv := C.run hb hz.1 hz₀
  have hs : reading (Edge.trace hp b) (C.historyAt y) (p.w.T+d.val) ≠
      reading (Edge.trace hp b) (C.historyAt z) (p.w.T+d.val) := by
    rw [C.prescribed hy.1 d,C.prescribed hz.1 d]
    exact hne
  exact ⟨_,_,hu,hv,hu.histories hv hs,hy.2.1,hz.2.1,hy.2.2.1,hz.2.2.1,
    hy.2.2.2,hz.2.2.2,he,hu.terminal hv hp.1 (local_solution hp) (hd.time d.property) hs,
    d.val,d.property,hs⟩

end ThinFilm
