module

public import Solution.Holomorphic.Sum

/-! Uniform limits of linear observations of a single analytic map
between normed complex spaces, including the derivative limit. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal

namespace ThinFilm.Holomorphic

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {ι : Type} {l : Filter ι} [l.NeBot] {L : ι → G →L[ℂ] F} {f : E → F}
  {s : Set E} {x : E} {C : ℝ} {g : E → G}

theorem uniform (hg : AnalyticAt ℂ g x) (hs : s ∈ 𝓝 x)
    (hu : TendstoUniformlyOn (fun i y => L i (g y)) f l s)
    (hc : ∀ y ∈ s, ‖f y‖ ≤ C) :
    AnalyticAt ℂ f x ∧ ∀ v, Tendsto (fun i => L i (fderiv ℂ g x v)) l
      (𝓝 (fderiv ℂ f x v)) := by
  obtain ⟨q,a,ha⟩ := hg
  have ho : eball x a ∈ 𝓝 x := isOpen_eball.mem_nhds (mem_eball_self ha.r_pos)
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs ho)
  have hi : closedBall x R ⊆ s := h.trans inter_subset_left
  obtain ⟨p,hp,hl⟩ := local_series hR (h.trans inter_subset_right)
    (fun i => ⟨_,(L i).comp_hasFPowerSeriesOnBall ha⟩) (hu.mono hi) (fun _ hy => hc _ (hi hy))
  refine ⟨⟨p,hp⟩,fun v => ?_⟩
  rw [hp.hasFDerivAt.fderiv]
  apply ((hl 1).eval_const (fun _ => v)).congr'
  apply Eventually.of_forall
  intro i
  refine (terms_one ((L i) ∘ g) x v).trans ?_
  rw [((L i).hasFDerivAt.comp x ha.analyticAt.differentiableAt.hasFDerivAt).fderiv]
  rfl

end ThinFilm.Holomorphic
