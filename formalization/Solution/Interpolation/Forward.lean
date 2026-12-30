module

public import Solution.Interpolation.Displacement

/-! Analyticity and the real derivative of the nonlinear map (6.1).
The sample projections act on the Hölder path built from the edge limit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Family
open Implicit Modes

variable {p : Setting} (hp : p.Valid) {b : ℝ} {D : Finset ℝ} (B : Family p.w D)

def samples (D : Finset ℝ) : Edge.Observed hp →L[ℝ] (↥D → ℝ) :=
  ContinuousLinearMap.pi fun d : ↥D =>
    Complex.reCLM.comp ((Curve.ev (c := obsTime hp) (p.w.T + d.val)).restrictScalars ℝ)

def forward (b : ℝ) (x : Data D) : Data D :=
  (B.displacement x,samples hp D (Edge.mapping hp b (B.coordinates hp x)))

def jac (b : ℝ) : Data D →L[ℝ] Data D :=
  B.displacement.prod ((samples hp D).comp
    (((fderiv ℂ (Edge.mapping hp b) 0).restrictScalars ℝ).comp (B.coordinates hp)))

theorem forward_eq (hb : Zone b) (hD : Delays p.w D) {x : Data D}
    (hx : ‖B.coordinates hp x‖ < radius hp) :
    B.forward hp b x = dataMap (Edge.trace hp b) D (B.basis x) := by
  refine Prod.ext (B.displacement_eq hp.1 _) (funext fun d => ?_)
  exact congrArg Complex.re (Edge.eval_mapping hp hb hx (hD.time d.property))

theorem coord_zero : B.coordinates hp 0 = 0 := by
  rw [coord_eq,map_zero,show complexify 0 = 0 by ext1; simp [complexify],Input.control_zero]

theorem at_zero (hb : Zone b) (hD : Delays p.w D) :
    B.forward hp b 0 = 0 := by
  have hh : ‖B.coordinates hp 0‖ < radius hp := by rw [B.coord_zero]; exact Edge.origin hp
  rw [B.forward_eq hp hb hD hh,map_zero]
  refine Prod.ext (by simp [dataMap]) (funext fun d => ?_)
  change ((Edge.trace hp b).θ (complexify 0) _).re = 0
  rw [show complexify 0 = 0 by ext1; simp [complexify],Edge.trace_zero hp hb (hD.time d.property)]
  rfl

theorem forward_analytic (hb : Zone b) : AnalyticAt ℝ (B.forward hp b) 0 := by
  have ha : AnalyticAt ℝ (Edge.mapping hp b) (B.coordinates hp 0) := by
    rw [B.coord_zero]
    exact (Edge.analytic hp hb (Edge.origin hp)).1.restrictScalars
  exact (B.displacement.analyticAt _).prod (((samples hp D).analyticAt _).comp
    (ha.comp ((B.coordinates hp).analyticAt _)))

theorem forward_deriv (hb : Zone b) : HasFDerivAt (B.forward hp b) (B.jac hp b) 0 := by
  have hd := (Edge.analytic hp hb (Edge.origin hp)).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hd' := (B.coordinates hp).hasFDerivAt (x := 0)
  have ho : HasFDerivAt (Edge.mapping hp b)
      ((fderiv ℂ (Edge.mapping hp b) 0).restrictScalars ℝ) (B.coordinates hp 0) := by
    rw [B.coord_zero]
    exact hd
  have he := ho.comp 0 hd'
  exact B.displacement.hasFDerivAt.prodMk ((samples hp D).hasFDerivAt.comp 0 he)

theorem jac_eval (x : Data D) (d : ↥D) :
    (B.jac hp b x).2 d =
      ((Edge.trace hp b).linear (complexify (B.basis x)) (p.w.T + d.val)).re := rfl

end ThinFilm.Family
