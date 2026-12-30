module

public import Solution.Response.Law

/-! Pair the time derivative with the semigroup after applying the bounded
inverse. In this calculation the forcing is a continuous X-valued function
even as s approaches t. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Sector Orbit

variable {p : Setting} {η : Profile} {s t : ℝ} (hp : p.Valid)

theorem reverse_d (hst : s < t) {f : ℝ → X} {v : X} (hd : HasDerivAt f v s) :
    HasDerivAt (fun r => S (t-r) (f r)) (D (t-s) (f s) + S (t-s) v) s := by
  have he := (S_has (sub_pos.mpr hst)).scomp s ((hasDerivAt_id' s).const_sub t)
  rw [neg_smul,one_smul,neg_neg] at he
  have hh := (ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ).hasFDerivAt.comp_hasDerivAt s he
  exact hh.clm_apply hd

def evolving (η : Profile) (t s : ℝ) :=
  S (t-s) (inverseX (pivot (Y hp η) s))

theorem evolving_deriv (hη : Input p η) (ht : t ∈ p.w.observe) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (evolving hp η t) (η s • S (t-s) seed) s := by
  have hs' : s ∈ Ioo 0 p.w.τ := ⟨hs.1,hs.2.trans_le ht.2⟩
  have hs'' : s ∈ p.w.times := Ioo_subset_Icc_self hs'
  have hd := (Y_has hp hη hs'').hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  apply (reverse_d hs.2 (clm_d inverseX hd)).congr_deriv
  rw [← op_eval,DS (sub_pos.mpr hs.2),add_comm,← map_add,transformed hp _ hs'',map_smul]

theorem evolving_cts (hη : Input p η) (t : ℝ) :
    ContinuousOn (evolving hp η t) p.w.times := by
  have hc : ContinuousOn (pivot (Y hp η)) p.w.times := fun _ hs =>
    (Y_has hp hη hs).continuousWithinAt
  exact strong_apply (inverseX.continuous.comp_continuousOn hc) (continuousOn_const.sub continuousOn_id)

include hp in
theorem integral_support {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (hη : Input p η) (ht : p.w.b ≤ t) (f : ℝ → F) :
    (∫ s in (0:ℝ)..t, η s • f s) = ∫ s in Ioo p.w.a p.w.b, η s • f s := by
  have hh : 0 ≤ t := (hp.1.2.1.trans hp.1.2.2.1).le.trans ht
  have he (a b : ℝ) (h : Icc p.w.a p.w.b ⊆ Icc a b) :
      (∫ s in Icc a b, η s • f s) = ∫ s, η s • f s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [hη.vanishes (mt (@h s) hs),zero_smul]
  rw [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioo,
    he 0 t (Icc_subset_Icc hp.1.2.1.le ht),he _ _ Subset.rfl]

theorem integrated (hη : Input p η) (ht : t ∈ p.w.observe) :
    inverseX (pivot (Y hp η) t) =
      ∫ s in Ioo p.w.a p.w.b, η s • S (t-s) seed := by
  have ht' := hp.1.tail ht
  have hc : Continuous (fun s => η s • S (t-s) seed) :=
    (hη.continuous hp).smul ((strong seed).comp (continuous_const.sub continuous_id))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.1
    ((evolving_cts hp hη t).mono (Icc_subset_Icc_right ht.2))
    (fun _ hs => evolving_deriv hp hη ht hs) (hc.intervalIntegrable _ _)
  rw [evolving,evolving,Y_zero hp hη,map_zero,map_zero,sub_self,S_zero,one_apply_eq_self,
    sub_zero,integral_support hp hη (hp.1.2.2.2.1.le.trans ht.1) (fun s => S (t-s) seed)] at he
  exact he.symm

end ThinFilm.Variation
