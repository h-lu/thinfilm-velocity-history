module

public import Solution.Orbit.Riesz

/-! Spatial powers along any positive-time orbit. The half-step expression
selects representatives in the genuine graph domain at every positive time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Sector

def Propagates (u : ℝ → X) : Prop := ∀ t > 0, ∀ s > 0, u (t+s) = S t (u s)
def raised (u : ℝ → X) (t : ℝ) : X := D (t/2) (u (t/2))
def rep (u : ℝ → X) (t : ℝ) := solve (raised u t)

namespace Propagates
variable {u : ℝ → X} {s t : ℝ}

theorem lower (h : Propagates u) (ht : 0 < t) : inverseX (raised u t) = u t := by
  have hp := half_pos ht
  rw [raised,← op_eval,SD hp,← h _ hp _ hp,add_halves]

theorem raise (h : Propagates u) : Propagates (raised u) := by
  intro t ht s hs
  apply inverseX_injective
  rw [h.lower (add_pos ht hs),← op_eval,(S_comm _).eq,op_eval,h.lower hs,h t ht s hs]

theorem data (h : Propagates u) (ht : 0 < t) :
    InD (rep u t) ∧ inX (rep u t) = u t ∧ B (rep u t) = raised u t :=
  ⟨solve_in _,h.lower ht,solve_B _⟩

theorem shift (h : Propagates u) (hs : 0 < s) (ht : s < t) :
    u =ᶠ[𝓝 t] fun r => S (r-s) (u s) := by
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [← h _ (sub_pos.mpr hr) _ hs,sub_add_cancel]

theorem analytic (h : Propagates u) : AnalyticOnNhd ℝ u (Ioi 0) := by
  intro t ht
  have hg : AnalyticAt ℝ (fun r => r - t/2) t := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℝ (fun r => S (r-t/2)) t :=
    (S_analytic _ (sub_pos.mpr (half_lt_self ht))).fun_comp (f := fun r => r - t/2) hg
  have hc := ((ContinuousLinearMap.apply ℂ X (u (t/2))).restrictScalars ℝ).analyticAt (S (t-t/2))
  exact (hc.comp (f := fun r => S (r-t/2)) ha).congr (h.shift (half_pos ht) (half_lt_self ht)).symm

theorem has (h : Propagates u) (ht : 0 < t) :
    HasDerivAt u (-raised u t) t := by
  have hs := sub_pos.mpr (half_lt_self ht)
  have hd := (S_apply_has hs (u (t/2))).scomp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [one_smul] at hd
  apply (hd.congr_of_eventuallyEq (h.shift (half_pos ht) (half_lt_self ht))).congr_deriv
  rw [raised,sub_half]

theorem inV_eq (h : Propagates u) (ht : 0 < t) : inV (rep u t) = weakInverse (raised u t) := by
  rw [(h.data ht).1.coord,(h.data ht).2.2]

theorem graph_analytic (h : Propagates u) : AnalyticOnNhd ℝ (graph (rep u)) (Ioi 0) := by
  intro t ht
  apply ((h.analytic t ht).prod (h.raise.analytic t ht)).congr
  filter_upwards [lt_mem_nhds ht] with s hs
  exact Prod.ext (h.data hs).2.1.symm (h.data hs).2.2.symm

end Propagates

theorem Sector.D_prop (x : X) : Propagates (fun t => D t x) := by
  intro t ht s hs
  apply inverseX_injective
  dsimp only
  rw [← op_eval, SD (add_pos ht hs),← op_eval inverseX (S t),(S_comm t).eq,op_eval,
    ← op_eval inverseX (D s),SD hs,S_add ht.le hs.le,op_eval]

end ThinFilm
