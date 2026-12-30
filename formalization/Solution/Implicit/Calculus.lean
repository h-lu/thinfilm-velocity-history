module

public import Solution.Curve.Polynomial

/-! Calculus of the two nonlinear errors, before substitution of the
bounded linear coordinates constructed by maximal regularity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (m : E →L[ℂ] E →L[ℂ] E) (b d a : E × F →L[ℂ] E)

def rootTerm (y : E × F) :=
  m (b y) ((2:ℂ) • a y + m (b y) (a y)) + m (d y) ((2:ℂ) • (d y + m (b y) (d y)))

theorem root_analytic (y : E × F) : AnalyticAt ℂ (rootTerm m b d a) y := by
  have hb := (m.comp b).analyticAt y
  have hv := (m.comp d).analyticAt y
  have ha := a.analyticAt y
  have hd := d.analyticAt y
  exact (analytic_apply hb ((ha.const_smul (c := (2:ℂ))).add (analytic_apply hb ha))).add
    (analytic_apply hv ((hd.add (analytic_apply hb hd)).const_smul (c := (2:ℂ))))

theorem root_deriv : HasFDerivAt (rootTerm m b d a) (0 : E × F →L[ℂ] E) 0 := by
  have hb := (m.comp b).analyticAt 0
  have hv := (m.comp d).analyticAt 0
  have ha := a.analyticAt 0
  have hd := d.analyticAt 0
  have h₁ := quadratic_deriv hb.differentiableAt
    ((ha.const_smul (c := (2:ℂ))).add (analytic_apply hb ha)).differentiableAt
    (map_zero _) (by simp)
  have h₂ := quadratic_deriv hv.differentiableAt
    ((hd.add (analytic_apply hb hd)).const_smul (c := (2:ℂ))).differentiableAt
    (map_zero _) (by simp)
  simpa only [add_zero] using! h₁.add h₂

variable (J : FluxPolynomial G F) (u v : E × F →L[ℂ] G)

def sumChart (y : E × F) : E × F :=
  y + (rootTerm m b d a y,fderiv ℂ J.rem (u y) (v y))

@[simp] theorem sumChart_zero : sumChart m b d a J u v 0 = 0 := by
  simp [sumChart,rootTerm]

variable [CompleteSpace F]

theorem sumChart_analytic (y : E × F) : AnalyticAt ℂ (sumChart m b d a J u v) y :=
  analyticAt_id.add ((root_analytic m b d a y).prod
    (analytic_apply ((J.analytic _).fderiv.comp (u.analyticAt y)) (v.analyticAt y)))

theorem sumChart_deriv :
    HasFDerivAt (sumChart m b d a J u v) (ContinuousLinearMap.id ℂ (E × F)) 0 := by
  have hk := quadratic_deriv ((J.analytic _).fderiv.comp (u.analyticAt 0)).differentiableAt
    v.differentiableAt (by simp) (map_zero _)
  have h := (root_deriv m b d a).prodMk hk
  have he : ((0 : E × F →L[ℂ] E).prod (0 : E × F →L[ℂ] F)) = 0 :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [he] at h
  simpa only [add_zero] using! (hasFDerivAt_id (𝕜 := ℂ) (0 : E × F)).add h

end ThinFilm.Implicit
