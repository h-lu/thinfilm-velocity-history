module

public import Solution.Implicit.Cube

/-! Integrate the differentiated flux equation and recover (3.3)
in the weighted pivot at every time, including both endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {t : ℝ}

theorem eval_N (hp : p.Valid) (y : Param hp) (ht : t ∈ p.w.times) :
    ev t (N hp (input hp y)) = (Lift.poly hp).rem (ev t (base hp y),B (W hp y t)) := by
  rw [N,(Lift.poly hp).eval_rem _ ht,eval_input hp _ ht]

theorem N_initial (hp : p.Valid) (y : Param hp) : ev 0 (N hp (input hp y)) = 0 := by
  rw [N,(Lift.poly hp).eval_rem _ hp.initial,input_zero,FluxPolynomial.rem_zero]

theorem error_initial (hp : p.Valid) (y : Param hp) : ev 0 (fluxError hp y) = 0 := by
  rw [fluxError,N,(Lift.poly hp).eval_deriv _ _ hp.initial,tangent_zero,map_zero]

theorem N_d (hp : p.Valid) (y : Param hp) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (path (N hp (input hp y))) (ev t (fluxError hp y)) p.w.times t :=
  (Lift.poly hp).along (input hp y) (tangent hp y) ht (input_d hp y ht)

namespace Fits
variable (h : Fits hp u y)
include h

theorem second (t : ℝ) : ev t y.2 + ev t (fluxError hp y) = 0 := by
  have k := congrArg Prod.snd h.solve
  rw [chart,Prod.snd_add,drive_snd] at k
  rw [← map_add,k,map_zero]

theorem zero₂ : ev 0 y.2 = 0 := by
  have he := h.second 0
  rwa [error_initial,add_zero] at he

theorem forced (ht : t ∈ p.w.times) :
    force hp (source hp y) t + ev t (rate hp y) • inX (liftP p) +
      ev t (base hp y) • inX (Lift.residual p) + ev t (N hp (input hp y)) = 0 := by
  let f : ℝ → X := fun r => force hp (source hp y) r + ev r (rate hp y) • inX (liftP p) +
    ev r (base hp y) • inX (Lift.residual p) + ev r (N hp (input hp y))
  have h0 : f 0 = 0 := by
    simp only [f,(force_data hp (source hp y)).1.2.1,rate_zero,base_zero,
      N_initial,zero_smul,add_zero]
  apply (fullTime hp).vanish (f := f) h0 _ ht
  intro r hr
  have h₁ := clm_dw (ContinuousLinearMap.toSpanSingleton ℂ (inX (liftP p))) (rate_d hp y hr)
  have h₂ := clm_dw (ContinuousLinearMap.toSpanSingleton ℂ (inX (Lift.residual p))) (base_d hp y hr)
  apply ((((force_d hp (source hp y) hr).add h₁).add h₂).add (N_d hp y hr)).congr_deriv
  rw [eval_source hp y hr,source_zero,h.zero₂,sub_zero]
  simp only [ContinuousLinearMap.toSpanSingleton_apply]
  rw [← h.second r]
  abel

theorem solves : Solves p u (W hp y) := by
  rw [Lift.equation hp u _ (W_mem hp y).1 (W_zero hp y)]
  intro t ht
  rw [W_law hp y ht,(h.root_d ht).derivWithin (hp.ud _ ht),h.root ht,add_sub_cancel_left,
    ← eval_N hp y ht]
  exact h.forced ht

end Fits
end ThinFilm.Implicit
