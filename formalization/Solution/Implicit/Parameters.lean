module

public import Solution.Implicit.Driving

/-! Linear coordinates before applying the inverse function theorem.
They enforce the compatibility conditions at time zero for every
parameter, without adding any conditions to the competing solutions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve ContinuousLinearMap

variable {p : Setting} (hp : p.Valid) {t : ℝ}

def acc : Param hp →L[ℂ] PathSpace hp ℂ :=
  (anchor (fullTime hp)).comp (fst ℂ _ _)

def rate : Param hp →L[ℂ] PathSpace hp ℂ := (accum hp).comp (acc hp)

def base : Param hp →L[ℂ] PathSpace hp ℂ := (accum hp).comp (rate hp)

def times (f : X) : PathSpace hp ℂ →L[ℂ] PathSpace hp X :=
  post (fullTime hp) (toSpanSingleton ℂ f)

def source : Param hp →L[ℂ] PathSpace hp X :=
  snd ℂ _ _ - (times hp (inX (liftP p))).comp (acc hp) -
    (times hp (inX (Lift.residual p))).comp (rate hp)

def W (y : Param hp) := sol hp (source hp y)

def coord : Param hp →L[ℂ] EJets := (solution hp).comp (source hp)

def input : Param hp →L[ℂ] PathSpace hp Lift.Data :=
  pair (base hp) ((state hp).comp (source hp))

def tangent : Param hp →L[ℂ] PathSpace hp Lift.Data :=
  pair (rate hp) ((vel hp).comp (source hp))

variable (y : Param hp)

@[simp] theorem acc_zero : ev 0 (acc hp y) = 0 := anchor_zero y.1
@[simp] theorem rate_zero : ev 0 (rate hp y) = 0 := accum_zero hp (acc hp y)
@[simp] theorem base_zero : ev 0 (base hp y) = 0 := accum_zero hp (rate hp y)

theorem rate_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (path (rate hp y)) (ev t (acc hp y)) p.w.times t :=
  accum_d hp (acc hp y) ht

theorem base_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (path (base hp y)) (ev t (rate hp y)) p.w.times t :=
  accum_d hp (rate hp y) ht

theorem eval_times (f : X) (a : PathSpace hp ℂ) (ht : t ∈ p.w.times) :
    ev t (times hp f a) = ev t a • f := eval_post _ _ ht

theorem eval_source (ht : t ∈ p.w.times) :
    ev t (source hp y) = ev t y.2 - ev t (acc hp y) • inX (liftP p) -
      ev t (rate hp y) • inX (Lift.residual p) := by
  simp only [source,sub_apply,comp_apply,map_sub,eval_times hp _ _ ht]
  rfl

@[simp] theorem source_zero : ev 0 (source hp y) = ev 0 y.2 := by
  rw [eval_source hp y hp.initial,acc_zero,rate_zero,zero_smul,zero_smul,sub_zero,sub_zero]

theorem coord_eq : coord hp y = eJet p (W hp y) := rfl

theorem W_mem : InE₀ p (W hp y) := sol_data hp (source hp y)

theorem W_zero : EqOn (W hp y 0) 0 (Icc 0 R) :=
  ((W_mem hp y).1.dom hp.initial).unique InD.zero
    (((W_mem hp y).initial hp).2.1.trans InD.B_zero.symm)

theorem W_law : EqOn (parabolic p (W hp y)) (force hp (source hp y)) p.w.times :=
  sol_law hp _

theorem eval_input (ht : t ∈ p.w.times) :
    ev t (input hp y) = (ev t (base hp y), B (W hp y t)) := by
  rw [input,eval_pair _ _ y ht,comp_apply,eval_state hp _ ht]
  rfl

theorem eval_tangent (ht : t ∈ p.w.times) :
    ev t (tangent hp y) = (ev t (rate hp y),ev t (vel hp (source hp y))) :=
  eval_pair _ _ y ht

@[simp] theorem input_zero : ev 0 (input hp y) = 0 := by
  rw [eval_input hp y hp.initial]
  exact Prod.ext (base_zero hp y) ((W_mem hp y).initial hp).2.1

@[simp] theorem tangent_zero : ev 0 (tangent hp y) = 0 := by
  rw [eval_tangent hp y hp.initial,rate_zero,vel_zero]
  rfl

theorem input_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (path (input hp y)) (ev t (tangent hp y)) p.w.times t := by
  rw [eval_tangent hp y ht]
  apply ((base_d hp y ht).prodMk (sol_d hp (source hp y) ht)).congr
  · exact fun _ hs => eval_input hp y hs
  exact eval_input hp y ht

end ThinFilm.Implicit
