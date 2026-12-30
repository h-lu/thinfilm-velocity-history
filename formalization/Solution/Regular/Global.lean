module

public import Solution.Regular.Primitives

/-! The two global time regularity assertions in the exact Sobolev
coordinates. No differentiability of H at the dry endpoint is required. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Airy Modes

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {t : ℝ}

theorem q_sobolev (hp : p.Valid) (y : Param hp) (t : ℝ) :
    Sobolev 2 0 R (Qreal hp y t) := by
  apply (q_in hp y t).1.chain.re_sobolev length_pos
  rw [spatialJet_zero]
  exact fun _ _ => rfl

theorem q_first (hp : p.Valid) (y : Param hp) (t : ℝ) {z : ℝ} (hz : z ∈ Icc 0 R) :
    dz 1 (Qreal hp y t) z = (dz 1 (q hp y t) z).re := by
  have he : EqOn (Qreal hp y t) (Complex.reCLM ∘ spatialJet 0 R (q hp y t) 0) (Icc 0 R) := by
    rw [spatialJet_zero]; exact fun _ _ => rfl
  exact (q_in hp y t).1.chain.re_eq length_pos he (show 1 < 2 by decide) hz

theorem q_time (hp : p.Valid) (y : Param hp) :
    ContinuousOn (fun t => sobolevJet 2 0 R (Qreal hp y t)) p.w.times := by
  apply continuousOn_pi.mpr
  intro j
  have hl := (level j).continuous.comp_continuousOn (q_V hp y).1.continuousOn
  apply ((Complex.reCLM.compLpL 2 (dx 0 R)).continuous.comp_continuousOn hl).congr
  intro t _
  simp only [Function.comp_apply,(q_in hp y t).level_eq j (Nat.le_of_lt_succ j.isLt)]
  apply (q_in hp y t).1.chain.re_jet length_pos
  rw [spatialJet_zero]
  exact fun _ _ => rfl

def href (j : ℕ) : Profile := if j = 0 then wave else Modes.slope

theorem href_mem (j : ℕ) : MemLp (href j) 2 (dx 0 R) := by
  unfold href
  split
  · exact memLp_cts Lift.wave_cts
  exact Lift.slope_lp

def hlevel (v : Profile) (j : ℕ) := href j + dz (j+1) v

theorem h_chain {v : Profile} (hv : InV v) : SpatialChain 1 0 R (hlevel v) := by
  have h := Lift.wave_global.add hv.link₁
  refine ⟨?_,?_,h.mem⟩
  · rintro j hj
    interval_cases j
    exact h.ac
  · rintro j hj
    interval_cases j
    exact h.diff

theorem h_zero (hp : p.Valid) (u : ℝ → ℝ) (y : Param hp) (t : ℝ) :
    EqOn (Hreal hp u y t)
      (Complex.reCLM ∘ hlevel (excess p (complexify u) (W hp y) t) 0) (Icc 0 R) :=
  fun _ _ => rfl

namespace Fits
variable (h : Fits hp (complexify u) y)
include h

theorem Y_time : ContDiffOn ℝ 1
    (fun t => inV (excess p (complexify u) (W hp y) t)) p.w.times := by
  rw [contDiffOn_one_iff_derivWithin hp.ud]
  exact ⟨fun _ ht => (h.Y_d ht).differentiableWithinAt,
    ((q_V hp y).1.continuousOn.neg).congr
      fun _ ht => (h.Y_d ht).derivWithin (hp.ud _ ht)⟩

theorem h_sobolev (ht : t ∈ p.w.times) : Sobolev 1 0 R (Hreal hp u y t) :=
  (h_chain (h.Y_mem ht)).re_sobolev length_pos (h_zero hp u y t)

theorem h_time : ContDiffOn ℝ 1 (fun t => sobolevJet 1 0 R (Hreal hp u y t)) p.w.times := by
  apply contDiffOn_pi.mpr
  intro j
  have hv := ((level (j.val+1)).restrictScalars ℝ).contDiff.comp_contDiffOn h.Y_time
  have hr := (contDiffOn_const (c := squareClass (dx 0 R) (href j))).add hv
  apply ((Complex.reCLM.compLpL 2 (dx 0 R)).contDiff.comp_contDiffOn hr).congr
  intro t ht
  have he := h.Y_mem ht
  have hj := Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)
  have hk : MemLp (dz (j.val+1) (excess p (complexify u) (W hp y) t)) 2 (dx 0 R) :=
    he.1.2.2.2 _ hj
  rw [(h_chain he).re_jet length_pos (h_zero hp u y t) j,hlevel,
    square_add (href_mem _) hk,← he.level_eq _ hj]
  rfl

end Fits
end ThinFilm.Implicit
