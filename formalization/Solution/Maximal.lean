module

public import Solution.Time.Backward

/-! Lemma 3.2 by the closed-interval convolution estimate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
namespace Parabolic
variable {p : Setting} {f : ℝ → X}

def JCost (p : Setting) := 1+inverseCost p+‖inverseX‖*inverseCost p
def totalCost (p : Setting) := ‖pack‖*inverseCost p + JCost p

variable (hp : p.Valid)
include hp

theorem total_ge : 1 ≤ totalCost p := by
  have h := inv_good hp
  unfold totalCost JCost
  linarith [mul_nonneg (norm_nonneg pack) h.le,mul_nonneg (norm_nonneg inverseX) h.le]

variable (hf : InG₀ p f)
include hf

theorem graph_holder :
    HolderPath 1 p.α p.w.times (graph (build p f)) ∧
      ‖jet 1 p.α p.w.times (graph (build p f))‖ ≤
        ‖pack‖*inverseCost p * ‖jet 1 p.α p.w.times f‖ := by
  obtain ⟨hs,hn⟩ := state_holder hp hf
  have he := hs.postC hp.ud pack
  rw [graph_eq,mul_assoc]
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))⟩

theorem pivot_holder :
    HolderPath 2 p.α p.w.times (pivot (build p f)) ∧
      ‖jet 2 p.α p.w.times (pivot (build p f))‖ ≤ JCost p * ‖jet 1 p.α p.w.times f‖ := by
  obtain ⟨hs,hn⟩ := state_holder hp hf
  have hi := inv_good hp
  apply HolderPath.next hp.ud (fun _ ht => pivot_d hp hf ht) (hf.1.sub hs hp.ud)
  · refine (hf.1.sub_bound hs hp.ud).trans ?_
    rw [JCost,add_mul,add_mul,one_mul]
    exact le_add_of_le_of_nonneg (add_le_add le_rfl hn) (by positivity)
  intro t ht
  rw [pivot_build,JCost,add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_assoc]
  exact (inverseX.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hs.sup ht).trans hn) (norm_nonneg _))

theorem compatible : InE₀ p (build p f) ∧ eNorm p (build p f) ≤
    totalCost p * ‖jet 1 p.α p.w.times f‖ := by
  have hg := graph_holder hp hf
  have hv := pivot_holder hp hf
  have hw : InE p (build p f) :=
    ⟨fun _ _ => ⟨solve_in _,(solve_in _).memX⟩,hg.1,hv.1⟩
  refine ⟨⟨hw,?_,?_,?_⟩,?_⟩
  · simp only [graph_eq,state,primitive_self,map_zero]
  · rw [graph_eq,(clm_dw pack (state_d hp hf hp.initial)).derivWithin (hp.ud _ hp.initial),
      velocity,Schauder.full_zero,map_zero]
  · have he : EqOn (derivWithin (pivot (build p f)) p.w.times) (f - state p f) p.w.times :=
      fun _ ht => (pivot_d hp hf ht).derivWithin (hp.ud _ ht)
    have hd := (hf.1.has le_rfl hp.initial).sub (state_d hp hf hp.initial)
    rw [hf.2.2,velocity,Schauder.full_zero,sub_zero] at hd
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
    exact (hd.congr he (he hp.initial)).derivWithin (hp.ud _ hp.initial)
  rw [totalCost,add_mul]
  exact add_le_add hg.2 hv.2

end Parabolic
open Parabolic

/-- Lemma 3.2. Bounded isomorphism, written as forward and inverse bounds,
linearity, and unique solvability on the closed interval. -/
theorem maximal_regularity (p : Setting) (hp : p.Valid) :
    ∃ C : ℝ, 0 < C ∧
    (∀ W, InE₀ p W → InG₀ p (parabolic p W) ∧
      ‖jet 1 p.α p.w.times (parabolic p W)‖ ≤ C * eNorm p W) ∧
    (∀ W Z, InE₀ p W → InE₀ p Z → ∀ a : ℂ,
      InE₀ p (a • W + Z) ∧ EqOn (parabolic p (a • W + Z))
        (a • parabolic p W + parabolic p Z) p.w.times) ∧
    ∀ f, InG₀ p f → ∃ W, InE₀ p W ∧ EqOn (parabolic p W) f p.w.times ∧
      eNorm p W ≤ C * ‖jet 1 p.α p.w.times f‖ ∧
      ∀ Z, InE₀ p Z → EqOn (parabolic p Z) f p.w.times →
        ∀ t ∈ p.w.times, EqOn (Z t) (W t) (Icc 0 R) := by
  have hl := total_ge hp
  refine ⟨totalCost p,zero_lt_one.trans_le hl,?_,?_,?_⟩
  · intro W hW
    obtain ⟨hg,hb⟩ := hW.forward hp
    exact ⟨hg,hb.trans (le_mul_of_one_le_left (by unfold eNorm; positivity) hl)⟩
  · intro W Z hW hZ c
    exact ⟨hW.combine hZ hp c,hW.1.parabolic_comb hZ.1 hp c⟩
  intro f hf
  obtain ⟨hw,hc⟩ := compatible hp hf
  exact ⟨build p f,hw,law hp hf,hc,fun _ hz he => hz.unique hw hp he (law hp hf)⟩

end ThinFilm
