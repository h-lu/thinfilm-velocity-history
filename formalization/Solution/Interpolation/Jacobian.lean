module

public import Solution.Interpolation.Forward

/-! Each row of the Jacobian is a genuine convolution moment by (5.4).
The injectivity argument reuses the Gram form, including the first row. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes Orbit

variable {p : Setting} (hp : p.Valid) {b : ℝ} {D : Finset ℝ}
  {k g : ℝ → ℝ} (hb : Zone b) (hD : Delays p.w D)

namespace Family
variable (B : Family p.w D)

include hD in
theorem jac_moment (hr : Response (Edge.trace hp b) g) (x : Data D) (d : ↥D) :
    (B.jac hp b x).2 d =
      ∫ s, Cut.column p.w g d s * B.basis x s ∂dx p.w.a p.w.b := by
  rw [B.jac_eval,hr _ (B.input hp x) _ (hD.time d.property)]
  have he : (∫ s in Ioo p.w.a p.w.b, (g (p.w.T + d.val - s):ℂ) * complexify (B.basis x) s) =
      Complex.ofReal (∫ s, Cut.column p.w g d s * B.basis x s ∂dx p.w.a p.w.b) := by
    rw [← integral_complex_ofReal]
    simp only [complexify,Cut.column,Complex.ofReal_mul,dx]
  rw [he,Complex.ofReal_re]

theorem jac_equiv (hi : Function.Injective (B.jac hp b)) :
    ∃ e : Data D ≃L[ℝ] Data D, (e : Data D →L[ℝ] Data D) = B.jac hp b :=
  ⟨(LinearEquiv.ofInjectiveEndo (B.jac hp b).toLinearMap hi).toContinuousLinearEquiv,rfl⟩

end Family

theorem Cut.jac_inj (hk : Kernel k g) (hr : Response (Edge.trace hp b) g) (W : Cut p.w) :
    Function.Injective ((W.model hp.1 hk hD).jac hp b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  refine W.nondegenerate hp.1 hk hD x (congrArg Prod.fst hx) ?_
  intro d
  rw [← Family.jac_moment hp hD _ hr,hx]
  rfl

theorem Family.exists_regular :
    ∀ {ℓ : V →L[ℂ] ℂ}, LinearTrace ℓ → Zone b → Delays p.w D →
    ∃ B : Family p.w D, Function.Injective B.basis ∧ Function.Injective (B.jac hp b) := by
  intro ℓ hℓ hb' hD'
  obtain ⟨W⟩ := Cut.exists_cut hp.1
  have hk : Kernel (kernel ℓ) (response ℓ) := ⟨_,_,kernel_data hℓ⟩
  exact ⟨_,W.injective hp.1 hk hD',W.jac_inj hp hD' hk (Variation.response_eq hp hb' hℓ)⟩

end ThinFilm
