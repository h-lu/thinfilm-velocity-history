module

public import Solution.Holomorphic.Coefficients

/-! Convergence of the Taylor expansions. A common geometric majorant
allows the coefficient limit and the sum to be interchanged. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal

namespace ThinFilm.Holomorphic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ι : Type} {l : Filter ι} [l.NeBot] {φ : ι → E → F}
  {x y : E} {C r : ℝ}

omit [CompleteSpace F] in
theorem diag_bound {p : FormalMultilinearSeries ℂ E F} {n : ℕ}
    (hr : 0 < r) (he : ‖p n‖ * r ^ n ≤ C) (y : E) :
    ‖p n (fun _ => y)‖ ≤ C * (‖y‖/r)^n := by
  apply ((p n).le_opNorm _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

omit [l.NeBot] in
theorem sum_limit {p : FormalMultilinearSeries ℂ E F}
    (hr : 0 < r) (hy : ‖y‖ < r)
    (hl : ∀ n, Tendsto (fun i => terms (φ i) x n) l (𝓝 (p n)))
    (he : ∀ᶠ i in l, ∀ n, ‖terms (φ i) x n‖ * r^n ≤ C) :
    Tendsto (fun i => ∑' n, terms (φ i) x n (fun _ => y)) l
      (𝓝 (∑' n, p n (fun _ => y))) := by
  apply tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖y‖ / r) ((div_lt_one hr).mpr hy)).mul_left C)
  · exact fun n => (hl n).eval_const (fun _ => y)
  filter_upwards [he] with i hi using fun _ => diag_bound hr (hi _) _

theorem local_series {f : E → F} {R : ℝ} {a : ℝ≥0∞} (hR : 0 < R)
    (ha : closedBall x R ⊆ eball x a)
    (hf : ∀ i, ∃ q : FormalMultilinearSeries ℂ E F, HasFPowerSeriesOnBall (φ i) q x a)
    (hu : TendstoUniformlyOn φ f l (closedBall x R))
    (hc : ∀ y ∈ closedBall x R, ‖f y‖ ≤ C) :
    ∃ p : FormalMultilinearSeries ℂ E F, HasFPowerSeriesAt f p x ∧
      ∀ n, Tendsto (fun i => terms (φ i) x n) l (𝓝 (p n)) := by
  choose q hq using hf
  have han (i) : AnalyticOnNhd ℂ (φ i) (closedBall x R) := (hq i).analyticOnNhd.mono ha
  choose p hp using fun n => cauchy_map_iff_exists_tendsto.mp (cauchy_terms hR han hu n)
  change FormalMultilinearSeries ℂ E F at p
  let r : ℝ≥0 := ⟨R/Real.exp 1,by positivity⟩
  have hr : 0 < (r:ℝ) := div_pos hR (Real.exp_pos _)
  have hle : (r:ℝ) ≤ R := div_le_self hR.le (Real.one_le_exp zero_le_one)
  have he : ∀ᶠ i in l, ∀ n, ‖terms (φ i) x n‖ * (r:ℝ)^n ≤ C+1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with i hi
    intro n
    apply coefficient_bound hR (han i)
    intro z hz
    rw [← dist_zero_right,add_comm]
    apply (dist_triangle _ (f z) _).trans
    rw [dist_zero_right,dist_comm]
    exact add_le_add (hi z hz).le (hc _ hz)
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (C+1)
    intro n
    exact le_of_tendsto ((hp n).norm.mul_const _) (he.mono fun _ hi => hi n)
  refine ⟨p,⟨r,hrad,ENNReal.coe_pos.mpr hr,?_⟩,hp⟩
  intro y hy
  have hs := p.summable (eball_subset_eball hrad hy)
  rw [eball_coe,mem_ball,dist_zero_right] at hy
  have hm : x+y ∈ closedBall x R := by
    simpa [mem_closedBall,dist_eq_norm] using hy.le.trans hle
  have hy' : y ∈ eball 0 a := by
    simpa [mem_eball,edist_dist,dist_eq_norm] using ha hm
  have h₁ := sum_limit hr hy hp he
  have h₂ : Tendsto (fun i => ∑' n, terms (φ i) x n (fun _ => y)) l (𝓝 (f (x+y))) := by
    apply (hu.tendsto_at hm).congr'
    exact .of_forall fun i => ((hq i).hasSum_iteratedFDeriv hy').tsum_eq.symm
  exact (tendsto_nhds_unique h₁ h₂) ▸ hs.hasSum

end ThinFilm.Holomorphic
