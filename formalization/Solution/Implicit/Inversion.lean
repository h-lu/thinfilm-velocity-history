module

public import Solution.Lift.Polynomial

/-! Local analytic inversion at the origin, retaining both the actual
inverse equation and its exact derivative. Used again in finite dimensions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem invert_analytic {f : E → F} (D : E ≃L[𝕜] F) (h₀ : f 0 = 0)
    (ha : AnalyticAt 𝕜 f 0) (hd : HasFDerivAt f (D : E →L[𝕜] F) 0) :
    ∃ g : F → E, g 0 = 0 ∧ AnalyticAt 𝕜 g 0 ∧
      HasFDerivAt g (D.symm : F →L[𝕜] E) 0 ∧
      (∀ᶠ x in 𝓝 (0:E), g (f x) = x) ∧ (∀ᶠ y in 𝓝 (0:F), f (g y) = y) := by
  have h := ha.hasStrictFDerivAt.congr_fderiv hd.fderiv
  have hinv := (h.toOpenPartialHomeomorph f).analyticAt_symm'
    h.mem_toOpenPartialHomeomorph_source ha (i := D) hd.fderiv
  have hz := h.localInverse_apply_image
  have hder := h.to_localInverse.hasFDerivAt
  have hright := h.eventually_right_inverse
  change AnalyticAt 𝕜 (h.localInverse f D 0) (f 0) at hinv
  rw [h₀] at hz hder hinv hright
  exact ⟨_,hz,hinv,hder,h.eventually_left_inverse,hright⟩

end ThinFilm
