module

public import Solution.Sampling.Propagation

/-! The bounded slope coordinate at time T and its derivative.
For real histories the complex L² distance in this coordinate equals
the physical terminal distance with Lebesgue measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Terminal
open Implicit Curve

variable {p : Setting} (hp : p.Valid)

def slope : Param hp →L[ℂ] Flat :=
  (level 1).comp (weakInverse.comp ((ev p.w.T).comp ((state hp).comp (source hp))))

theorem slope_eq (y : Param hp) : slope hp y = level 1 (inV (W hp y p.w.T)) := by
  rw [slope,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    eval_state hp _ hp.1.atT,((W_mem hp y).1.dom hp.1.atT).coord]
  rfl

def terminal (x : U p) : Flat := slope hp (param hp x)

theorem derivative :
    HasFDerivAt (terminal hp) (((slope hp).comp (drive hp)).restrictScalars ℝ) 0 :=
  ((slope hp).hasFDerivAt.comp 0 (param_deriv hp)).restrictScalars ℝ

theorem class_eq (u : Profile) :
    terminal hp (control p u) = squareClass (dx 0 R) (dz 1 ((branch hp).W u p.w.T)) := by
  rw [terminal,slope_eq,((W_mem hp _).1.dom hp.1.atT).1.level_eq 1 (by decide)]
  rfl

variable {u v : ℝ → ℝ} {L : TraceMap p} {F : Set ℝ}

theorem identity (hu : Run (branch hp) L F u) (hv : Run (branch hp) L F v)
    {z : ℝ} (hz : z ∈ Icc 0 R) :
    ↑(difference (branch hp) u v z) =
      dz 1 ((branch hp).W (complexify u) p.w.T) z -
      dz 1 ((branch hp).W (complexify v) p.w.T) z := by
  rw [difference,Complex.ofReal_sub,← (hu.realSolution.1 _ hp.1.atT _ hz).1,
    ← (hv.realSolution.1 _ hp.1.atT _ hz).1,filmC,filmC,
    hu.2.2.1.1.tail_height hp hp.1.observedT,hv.2.2.1.1.tail_height hp hp.1.observedT,
    Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]

theorem distance (hu : Run (branch hp) L F u) (hv : Run (branch hp) L F v) :
    ‖terminal hp (control p (complexify u)) - terminal hp (control p (complexify v))‖ =
    ‖squareClass (dx 0 R) (difference (branch hp) u v)‖ := by
  have hl (a : Profile) : MemLp (dz 1 ((branch hp).W a p.w.T)) 2 (dx 0 R) :=
    ((W_mem hp _).1.dom hp.1.atT).1.slope_mem
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [class_eq,class_eq,← square_sub (hl _) (hl _),square_norm_sq ((hl _).sub (hl _)),
    square_norm_sq (hu.difference_lp hv hp.1)]
  apply integral_congr_ae
  filter_upwards [dx_ae 0 R] with z hz
  rw [Pi.sub_apply,← identity hp hu hv (Ioo_subset_Icc_self hz),Complex.norm_real]

end ThinFilm.Terminal
