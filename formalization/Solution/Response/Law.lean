module

public import Solution.Response.Drive

/-! Equation (5.5) for the derivative already constructed in §4.
Its inverse image in the pivot is used for the Duhamel calculation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Implicit Orbit

variable {p : Setting} {η : Profile} {t : ℝ} (hp : p.Valid)

def Y (η : Profile) := linearMass p η (Edge.Z hp η)

def velocity (η : Profile) (t : ℝ) :=
  -(B (Edge.Z hp η t) + (η t / 3) • inX (Lift.residual p))

theorem Z_dom (η : Profile) (ht : t ∈ p.w.times) : InD (Edge.Z hp η t) :=
  (W_mem hp _).1.dom ht

theorem Y_eq (η : Profile) (t : ℝ) :
    Y hp η t = (η t / 3) • liftP p + Edge.Z hp η t := by
  ext1 z
  simp only [Y,linearMass,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Y_mem (η : Profile) (ht : t ∈ p.w.times) : InV (Y hp η t) := by
  rw [Y_eq]
  exact ((Lift.admissible hp).smul _).add (Z_dom hp η ht).1

theorem Y_obs (hη : Input p η) (ht : t ∈ p.w.observe) :
    Y hp η t = Edge.Z hp η t := by
  rw [Y_eq,hη.tail hp ht,zero_div,zero_smul,zero_add]

theorem Y_start (hη : Input p η) : EqOn (Y hp η 0) 0 (Icc 0 R) := by
  rw [Y_eq,hη.vanishes hp.start,zero_div,zero_smul,zero_add]
  exact W_zero hp _

theorem Y_zero (hη : Input p η) : pivot (Y hp η) 0 = 0 := by
  rw [pivot,inX_congr (Y_mem hp η hp.initial).memX ((dx_ae 0 R).mono fun _ hz =>
    Y_start hp hη (Ioo_subset_Icc_self hz)),inX_zero]

theorem Y_pivot (η : Profile) (ht : t ∈ p.w.times) :
    pivot (Y hp η) t = pivot (Edge.Z hp η) t + (η t/3) • inX (liftP p) := by
  rw [pivot,Y_eq,((Lift.admissible hp).smul _).inX_add (Z_dom hp η ht).1,
    (Lift.admissible hp).inX_smul,add_comm]
  rfl

theorem Y_has (hη : Input p η) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (pivot (Y hp η)) (velocity hp η t) p.w.times t := by
  have hw : InE₀ p (Edge.Z hp η) := W_mem hp _
  have he := (hw.1.2.2.has (by decide) ht).add (clm_dw
    (ContinuousLinearMap.toSpanSingleton ℂ (inX (liftP p))) ((hη.1.has (by decide) ht).div_const 3))
  apply (he.congr (fun _ hs => Y_pivot hp η hs) (Y_pivot hp η ht)).congr_deriv
  rw [ContinuousLinearMap.toSpanSingleton_apply,velocity,eq_neg_iff_add_eq_zero]
  have h := linear_equation hp hη ht
  rw [parabolic] at h
  exact Eq.trans (by abel) h

theorem linear_law (hη : Input p η) : LinearLaw p η (Y hp η) := by
  refine ⟨Y_start hp hη,fun _ ht => ⟨Y_mem hp η ht,(Y_mem hp η ht).memX,_,Y_has hp hη ht,?_⟩⟩
  intro v hv
  have hw := Z_dom hp η ht
  rw [velocity,Y_eq,form_add_left ((Lift.admissible hp).smul _) hw.1 hv,
    form_smul_left (Lift.admissible hp) hv,Lift.pair hp hv,hw.pair hv,
    inner_neg_right,inner_add_right,inner_smul_right]
  ring

theorem transformed (η : Profile) (ht : t ∈ p.w.times) :
    inverseX (velocity hp η t) + pivot (Y hp η) t = η t • seed := by
  rw [velocity,map_neg,map_add,map_smul,(Z_dom hp η ht).inverse,Y_pivot hp η ht,pivot,
    Lift.lift_seed hp,smul_add,smul_smul,div_mul_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0)]
  abel

end ThinFilm.Variation
