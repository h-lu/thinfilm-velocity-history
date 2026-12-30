module

public import Solution.Interpolation.Family

/-! A single smooth nonnegative weight supported strictly inside the
control interval, positive on an open interval for the independence test. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

structure Cut (w : Window) where
  bump : ℝ → ℝ
  smooth : ContDiff ℝ ∞ bump
  compact : HasCompactSupport bump
  support : tsupport bump ⊆ Ioo w.a w.b
  nonneg : ∀ s, 0 ≤ bump s
  positive : ∃ a b, a < b ∧ Ioo a b ⊆ Ioo w.a w.b ∧ ∀ s ∈ Ioo a b, 0 < bump s

namespace Cut
variable {w : Window}

theorem exists_cut (hw : w.Valid) : Nonempty (Cut w) := by
  obtain ⟨c,hc⟩ := nonempty_Ioo.mpr hw.2.2.1
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hc)
  let f : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨⟨f,f.contDiff,f.hasCompactSupport,?_,f.nonneg',?_⟩⟩
  · rw [f.tsupport_eq]; exact hsub
  have hm : Ioo (c-r) (c+r) ⊆ Metric.ball c f.rOut := by
    intro s hs
    rw [Metric.mem_ball,Real.dist_eq]
    change |s-c| < r
    exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact ⟨c-r,c+r,by linarith,hm.trans (Metric.ball_subset_closedBall.trans hsub),
    fun _ hs => f.pos_of_mem_ball (hm hs)⟩

variable (W : Cut w) {g : ℝ → ℝ}

theorem product (hg : ∀ t ∈ Ioo w.a w.b, ContDiffAt ℝ ∞ g t) :
    SmoothInput w (fun t => W.bump t * g t) := by
  refine ⟨?_,W.compact.mul_right,tsupport_mul_subset_left.trans W.support⟩
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ Ioo w.a w.b
  · exact W.smooth.contDiffAt.mul (hg _ ht)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport W.bump).isOpen_compl.eventually_mem
    (show t ∉ tsupport W.bump from mt (@W.support t) ht)] with s hs
  rw [image_eq_zero_of_notMem_tsupport hs,zero_mul]

end Cut
end ThinFilm
