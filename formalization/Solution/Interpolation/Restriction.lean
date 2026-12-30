module

public import Solution.Interpolation.Jacobian

/-! An analytic inverse on open sets with the forward domain confined to
a prescribed neighborhood. Both analyticity claims concern all points
of the resulting open sets. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem restricted_inverse {f : E → E} (L : E ≃L[ℝ] E) (hf : f 0 = 0)
    (ha : AnalyticAt ℝ f 0) (hd : HasFDerivAt f (L : E →L[ℝ] E) 0)
    {P : E → Prop} (hP : ∀ᶠ x in 𝓝 0, P x) :
    ∃ e : OpenPartialHomeomorph E E, 0 ∈ e.source ∧ 0 ∈ e.target ∧ e 0 = 0 ∧
      AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target ∧
      ∀ x ∈ e.source, P x ∧ e x = f x := by
  have h := ha.hasStrictFDerivAt.congr_fderiv hd.fderiv
  let e := h.toOpenPartialHomeomorph f
  have h₀ : (0:E) ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have he : AnalyticAt ℝ e.symm (f 0) := e.analyticAt_symm' h₀ ha (i := L) hd.fderiv
  have hi := ha.continuousAt.tendsto.eventually he.eventually_analyticAt
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp (hP.and (ha.eventually_analyticAt.and hi))
  have hz' : (0:E) ∈ (e.restrOpen s ho).source := ⟨h₀,hz⟩
  refine ⟨e.restrOpen s ho,hz',?_,hf,fun x hx => (hs hx.2).2.1,?_,
    fun x hx => ⟨(hs hx.2).1,rfl⟩⟩
  · have ht := (e.restrOpen s ho).map_source hz'
    change f 0 ∈ _ at ht
    rwa [hf] at ht
  intro y hy
  have hx := (e.restrOpen s ho).map_target hy
  have he' : AnalyticAt ℝ e.symm (e (e.symm y)) := (hs hx.2).2.2
  rw [e.right_inv hy.1] at he'
  exact he'

end ThinFilm
