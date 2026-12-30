module

public import Solution.Lift.Quadratic

/-! A common polynomial for the instantaneous flux and for its lift to
Hölder paths. Its four coefficients are specified by the film below. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem analytic_apply {x : E} {A : E → F →L[ℂ] G} {f : E → F}
    (hA : AnalyticAt ℂ A x) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => A y (f y)) x :=
  ((ContinuousLinearMap.id ℂ (F →L[ℂ] G)).analyticAt_bilinear _).comp (hA.prod hf)

theorem quadratic_deriv {A : E → F →L[ℂ] G} {f : E → F}
    (hA : DifferentiableAt ℂ A 0) (hf : DifferentiableAt ℂ f 0)
    (hA₀ : A 0 = 0) (hf₀ : f 0 = 0) :
    HasFDerivAt (fun y => A y (f y)) (0 : E →L[ℂ] G) 0 := by
  simpa only [hA₀,hf₀,ContinuousLinearMap.zero_comp,map_zero,add_zero] using
    hA.hasFDerivAt.clm_apply hf.hasFDerivAt

structure FluxPolynomial (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  L : E →L[ℂ] F
  M : E →L[ℂ] F →L[ℂ] F
  C : E →L[ℂ] F →L[ℂ] F
  P : E →L[ℂ] E →L[ℂ] F

namespace FluxPolynomial
variable (J : FluxPolynomial E F)

def shift (f : E → F) (x : E) := f x + J.M x (f x)
def cross (x : E) := (3:ℂ) • J.P x x + J.C x (J.P x x)
def total (x : E) := J.shift (J.shift (J.shift J.L)) x - J.shift J.cross x
def rem (x : E) := J.total x - J.L x

theorem shift_analytic {x : E} {f : E → F} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (J.shift f) x :=
  hf.add (analytic_apply (J.M.analyticAt _) hf)

theorem shift_deriv {f : E → F} {L : E →L[ℂ] F}
    (hf : HasFDerivAt f L 0) (h : f 0 = 0) : HasFDerivAt (J.shift f) L 0 := by
  have hk := quadratic_deriv (J.M.differentiableAt) hf.differentiableAt (map_zero _) h
  simpa only [add_zero] using! hf.add hk

theorem analytic (x : E) : AnalyticAt ℂ J.rem x := by
  have hp := analytic_apply (J.P.analyticAt x) (analyticAt_id (𝕜 := ℂ) (z := x))
  have hc : AnalyticAt ℂ J.cross x :=
    hp.const_smul.add (analytic_apply (J.C.analyticAt x) hp)
  have hl := J.L.analyticAt x
  exact ((J.shift_analytic (J.shift_analytic (J.shift_analytic hl))).sub
    (J.shift_analytic hc)).sub hl

@[simp] theorem total_zero : J.total 0 = 0 := by simp [total,shift,cross]
@[simp] theorem rem_zero : J.rem 0 = 0 := by simp [rem]

theorem rem_deriv : HasFDerivAt J.rem (0 : E →L[ℂ] F) 0 := by
  have hp : HasFDerivAt (fun y => J.P y y) (0 : E →L[ℂ] F) 0 :=
    quadratic_deriv J.P.differentiableAt (differentiableAt_id) (map_zero _) rfl
  have hq := quadratic_deriv J.C.differentiableAt hp.differentiableAt (map_zero _)
    (by simp)
  have hc : HasFDerivAt J.cross (0 : E →L[ℂ] F) 0 := by
    simpa only [smul_zero,add_zero] using! (hp.const_smul (3:ℂ)).add hq
  have h₁ := J.shift_deriv J.L.hasFDerivAt (map_zero _)
  have h₂ := J.shift_deriv h₁ (by simp [shift])
  have h₃ := J.shift_deriv h₂ (by simp [shift])
  have h₄ := J.shift_deriv hc (by simp [cross])
  simpa only [sub_zero,sub_self] using! (h₃.sub h₄).sub J.L.hasFDerivAt

@[simp] theorem deriv_zero : fderiv ℂ J.rem 0 = 0 := J.rem_deriv.fderiv

end FluxPolynomial
end ThinFilm
