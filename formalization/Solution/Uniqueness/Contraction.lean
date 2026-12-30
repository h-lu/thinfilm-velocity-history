module

public import Solution.Implicit.Equation

/-! Small strict Lipschitz estimate at order zero. The comparison
does not presuppose compatibility of time derivatives at the initial time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal

namespace ThinFilm.Uniqueness
open Curve Schauder

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem absorption (A : E × F →L[ℂ] G) (J : FluxPolynomial G F)
    {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : E) (x y : F), ‖a‖ < r → ‖x‖ < r → ‖y‖ < r →
      ‖x-y‖ ≤ C * ‖J.rem (A (a,y)) - J.rem (A (a,x))‖ → x = y := by
  have ha := (J.analytic _).comp (A.analyticAt 0)
  have hd := ha.hasStrictFDerivAt
  have he : fderiv ℂ (J.rem ∘ A) 0 = 0 := by
    have h : HasFDerivAt J.rem (0 : G →L[ℂ] F) (A 0) := by rw [map_zero]; exact J.rem_deriv
    rw [(h.comp 0 A.hasFDerivAt).fderiv,ContinuousLinearMap.zero_comp]
  rw [he] at hd
  let K : ℝ≥0 := ⟨1/(2*C),by positivity⟩
  have hk : ‖(0 : E × F →L[ℂ] F)‖₊ < K := by
    rw [nnNorm_zero]
    exact (show (0:ℝ) < 1/(2*C) by positivity)
  obtain ⟨s,hs,hl⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt K hk
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r,hr,fun a x y ha hx hy hxy => ?_⟩
  have ht (z : F) (hz : ‖z‖ < r) : (a,z) ∈ s :=
    h (by rwa [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,and_iff_right ha])
  have hn := lipschitzOnWith_iff_norm_sub_le.mp hl (ht y hy) (ht x hx)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _),
    norm_sub_rev y x] at hn
  have hb := hxy.trans (mul_le_mul_of_nonneg_left hn hC.le)
  change ‖x - y‖ ≤ C * (1/(2*C)*‖x-y‖) at hb
  rw [← mul_assoc,show C*(1/(2*C)) = 1/2 by field_simp] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

end

variable {c : Clock}

def cost (c : Clock) := (1+c.hi^c.α)*regularCost c.α

theorem positive (h : c.lo = 0) : 0 < cost c := by
  have hc : 0 < c.hi := h ▸ c.span
  exact mul_pos (by positivity) (cost_good c.exponent)

theorem estimate (h : c.lo = 0) {x f : Curve c X} (hf : ev 0 f = 0)
    (he : Equation c.hi (path f) (path x)) : ‖x‖ ≤ cost c * ‖f‖ := by
  have hx := (data x).2
  have hg := (data f).2
  have hf' := (data f).1
  rw [Clock.J,h] at hx hg hf'
  have hd := he.unique (equation hf' c.exponent hf)
  have hi := (full_holder hf' c.exponent hf (h ▸ c.span.le)).2
  rw [N,N,← HolderPath.jet_eq hd,hx,hg,← mul_assoc] at hi
  exact hi

end ThinFilm.Uniqueness
