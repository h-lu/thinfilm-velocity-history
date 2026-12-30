module

public import Solution.Response.SingularLift

/-! The integrated derivative of the chart at the origin. The two initial
constants vanish since the whole support lies strictly after time zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Implicit Curve

variable {p : Setting} {η : Profile} {t : ℝ} (hp : p.Valid)

def direction (η : Profile) := drive hp (control p η)

theorem d_snd (η : Profile) : (direction hp η).2 = 0 := rfl

theorem d_acc (hη : Input p η) (ht : t ∈ p.w.times) :
    ev t (acc hp (direction hp η)) = iteratedDerivWithin 2 η p.w.times t / 3 := by
  rw [direction,acc,ContinuousLinearMap.comp_apply,eval_anchor _ ht]
  change ev t (drive hp _).1 - ev 0 (drive hp _).1 = _
  rw [drive_fst hp hη ht,drive_fst hp hη hp.initial,hη.flat hp.start,zero_div,sub_zero]

theorem d_rate (hη : Input p η) (ht : t ∈ p.w.times) :
    ev t (rate hp (direction hp η)) = derivWithin η p.w.times t / 3 := by
  apply (fullTime hp).match_values (f := path (rate hp (direction hp η)))
    (g := fun r => derivWithin η p.w.times r / 3)
    (d := fun r => iteratedDerivWithin 2 η p.w.times r / 3) _ _ _ ht
  · change ev 0 _ = derivWithin η p.w.times 0 / 3
    rw [rate_zero,hη.initial_deriv hp,zero_div]
  · intro s hs
    rw [← d_acc hp hη hs]
    exact rate_d hp _ hs
  exact fun _ hs => (hη.accel hp hs).div_const _

theorem d_base (hη : Input p η) (ht : t ∈ p.w.times) :
    ev t (base hp (direction hp η)) = η t / 3 := by
  apply (fullTime hp).match_values (f := path (base hp (direction hp η)))
    (g := fun r => η r / 3)
    (d := fun r => derivWithin η p.w.times r / 3) _ _ _ ht
  · change ev 0 _ = η 0 / 3
    rw [base_zero,hη.vanishes hp.start,zero_div]
  · intro s hs
    rw [← d_rate hp hη hs]
    exact base_d hp _ hs
  exact fun _ hs => (hη.1.has (by decide) hs).div_const _

theorem cancellation (η : Profile) (ht : t ∈ p.w.times) :
    force hp (source hp (direction hp η)) t +
      ev t (rate hp (direction hp η)) • inX (liftP p) +
      ev t (base hp (direction hp η)) • inX (Lift.residual p) = 0 := by
  let y := direction hp η
  let f := fun t => force hp (source hp y) t +
    ev t (rate hp y) • inX (liftP p) + ev t (base hp y) • inX (Lift.residual p)
  have h₀ : f 0 = 0 := by
    simp only [f,(force_data hp (source hp y)).1.2.1,rate_zero,base_zero,zero_smul,add_zero]
  apply (fullTime hp).vanish (f := f) h₀ _ ht
  intro r hr
  have h₁ := clm_dw (ContinuousLinearMap.toSpanSingleton ℂ (inX (liftP p))) (rate_d hp y hr)
  have h₂ := clm_dw (ContinuousLinearMap.toSpanSingleton ℂ (inX (Lift.residual p))) (base_d hp y hr)
  apply (((force_d hp (source hp y) hr).add h₁).add h₂).congr_deriv
  rw [eval_source hp y hr,source_zero,show y.2 = 0 from d_snd hp η,zero_image,zero_image]
  simp only [ContinuousLinearMap.toSpanSingleton_apply]
  abel

theorem linear_equation (hη : Input p η) (ht : t ∈ p.w.times) :
    parabolic p (Edge.Z hp η) t +
      (derivWithin η p.w.times t / 3) • inX (liftP p) +
      (η t / 3) • inX (Lift.residual p) = 0 := by
  rw [← d_rate hp hη ht,← d_base hp hη ht]
  exact (show parabolic p (Edge.Z hp η) t = force hp (source hp (direction hp η)) t from
    W_law hp _ ht) ▸ cancellation hp η ht

end ThinFilm.Variation
