module

public import Solution.Sampling.Controls

/-! Different observed intercepts force different input histories and
terminal films. Continuation uses the entire closed tail interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Run
open Airy

variable {p : Setting} {A : Branch p} {L : TraceMap p} {F : Set ℝ}
  {u v : ℝ → ℝ} {t : ℝ} (hu : Run A L F u) (hv : Run A L F v)
include hu hv

theorem histories (hne : reading L u t ≠ reading L v t) :
    ∃ s ∈ Ioo p.w.a p.w.b, u s ≠ v s := by
  by_contra! h
  have he : u = v := by
    ext1 s
    by_cases hs : s ∈ Ioo p.w.a p.w.b
    · exact h s hs
    rw [hu.1.outside hs,hv.1.outside hs]
  exact hne (congrArg (fun w => reading L w t) he)

theorem difference_lp (hw : p.w.Valid) : MemLp (difference A u v) 2 (dx 0 R) :=
  memLp_cts ((hu.continuous_terminal hw length_pos).sub (hv.continuous_terminal hw length_pos))

theorem terminal (hw : p.w.Valid) (ha : LocalSolution A)
    (ht : t ∈ p.w.observe) (hne : reading L u t ≠ reading L v t) :
    ∃ z ∈ Ioo 0 R, difference A u v z ≠ 0 := by
  by_contra! h
  have he : EqOn (filmH A u p.w.T) (filmH A v p.w.T) (Icc 0 R) := by
    apply Measure.eqOn_Icc_of_ae_eq volume length_pos.ne _
      (hu.continuous_terminal hw length_pos) (hv.continuous_terminal hw length_pos)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact (dx_ae 0 R).mono fun z hz => sub_eq_zero.mp (h z hz)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hcont⟩ := ha
  have hs := hcont _ _ hu.2.2.1 hv.2.2.1 (fun z hz => by
    rw [(hu.realSolution.1 _ hw.atT z hz).1,(hv.realSolution.1 _ hw.atT z hz).1,he hz]) t ht
  apply hne
  apply tendsto_nhds_unique (hu.realTrace _ ht).2.1
  apply (hv.realTrace _ ht).2.1.congr'
  filter_upwards [wet_eventually] with z hz
  rw [filmH,filmH,hs (Ioo_subset_Icc_self hz)]

end ThinFilm.Run
