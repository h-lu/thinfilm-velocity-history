module

public import Solution.Curve.Bilinear

/-! Point evaluation intertwines the polynomial and its Fréchet
derivative. Thus differentiating the composed flux in real time yields
the same expression used in the complex implicit-function argument. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.FluxPolynomial
open Curve

variable {c : Clock} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {s t : ℝ}

variable (J : FluxPolynomial E F)

def lift (c : Clock) : FluxPolynomial (Curve c E) (Curve c F) :=
  ⟨post c J.L,bilin c J.M,bilin c J.C,bilin c J.P⟩

theorem eval_total (x : Curve c E) (ht : t ∈ c.J) :
    ev t ((J.lift c).total x) = J.total (ev t x) := by
  simp only [total,shift,cross,lift,map_add,map_sub,map_smul,eval_bilin _ _ _ ht,eval_post _ _ ht]

theorem eval_rem (x : Curve c E) (ht : t ∈ c.J) :
    ev t ((J.lift c).rem x) = J.rem (ev t x) := by
  rw [rem,map_sub,eval_total _ _ ht,rem]
  exact congrArg (_ - ·) (eval_post J.L x ht)

theorem eval_deriv (x y : Curve c E) (ht : t ∈ c.J) :
    ev t (fderiv ℂ (J.lift c).rem x y) = fderiv ℂ J.rem (ev t x) (ev t y) := by
  have hh : ((ev t : Curve c F →L[ℂ] F) ∘ (J.lift c).rem) =
      J.rem ∘ (ev t : Curve c E →L[ℂ] E) := funext fun x => J.eval_rem x ht
  have h₁ := (ev t : Curve c F →L[ℂ] F).hasFDerivAt.comp x
    ((J.lift c).analytic x).differentiableAt.hasFDerivAt
  rw [hh] at h₁
  have h₂ := (J.analytic (ev t x)).differentiableAt.hasFDerivAt.comp x (ev t).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) y

theorem along (x y : Curve c E) (ht : t ∈ c.J)
    (h : HasDerivWithinAt (path x) (ev t y) c.J t) :
    HasDerivWithinAt (path ((J.lift c).rem x)) (ev t (fderiv ℂ (J.lift c).rem x y)) c.J t := by
  rw [eval_deriv _ _ _ ht]
  have h' := ((J.analytic (path x t)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t h
  exact h'.congr (fun _ hz => J.eval_rem x hz) (J.eval_rem x ht)

end ThinFilm.FluxPolynomial
