module

public import Solution.Graph.Interior

/-! Bounded evaluations of the form-domain representatives and the
interior derivatives of inverse images. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a z : ℝ} {y : Profile} {j : ℕ}

theorem third_bound (ha : a ∈ Ioo 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ∀ z ∈ Icc a R, ‖dz 3 y z‖ ≤ C * ‖B y‖ := by
  obtain ⟨L,hL,hl⟩ := third_end_bound ha
  obtain ⟨C,hC,hc⟩ := fourth_bound ha
  refine ⟨L + √(R-a) * C, by positivity, fun y hy z hz => ?_⟩
  rw [hy.third_eval ha hz, add_mul, mul_assoc]
  refine (norm_add_le ..).trans (add_le_add (hl y hy) ?_)
  exact (prim_right_bound (fourthRhs_mem hy.1 (B y) ha) hz).trans
    (mul_le_mul_of_nonneg_left (hc y hy) (Real.sqrt_nonneg _))

theorem second_bound (ha : a ∈ Ioo 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ∀ z ∈ Icc a R, ‖dz 2 y z‖ ≤ C * ‖B y‖ := by
  obtain ⟨L,hL,hl⟩ := third_end_bound ha
  obtain ⟨C,hC,hc⟩ := fourth_bound ha
  have h := sub_pos.mpr ha.2
  refine ⟨√(R-a) * ((R-a)*C) + L*(R-a), by positivity, fun y hy z hz => ?_⟩
  rw [hy.second_eval ha hz, add_mul, mul_assoc, mul_assoc (R-a), mul_right_comm L]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · exact (bend_right_bound (fourthRhs_mem hy.1 (B y) ha) hz).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc y hy) h.le) (Real.sqrt_nonneg _))
  · rw [norm_mul, arm, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hz.2)]
    exact mul_le_mul (hl y hy) (sub_le_sub_left hz.1 _) (sub_nonneg.mpr hz.2) (by positivity)

theorem local_bound (ha : a ∈ Ioo 0 R) (hj : j < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ∀ z ∈ Icc a R, ‖dz j y z‖ ≤ C * ‖B y‖ := by
  have hR := length_pos
  have hm := Icc_subset_Icc ha.1.le (le_refl R)
  interval_cases j
  · refine ⟨1 + R * (√R * ‖weakInverse‖), by positivity, fun y hy z hz => ?_⟩
    rw [dz, iteratedDerivWithin_zero, add_mul, mul_assoc R, mul_assoc]
    apply le_add_of_nonneg_of_le (by positivity)
    refine (hy.1.bound (hm hz)).trans (mul_le_mul hz.2 ?_ (by positivity) hR.le)
    exact mul_le_mul (Real.sqrt_le_sqrt hz.2) hy.bound (norm_nonneg _) (Real.sqrt_nonneg _)
  · refine ⟨1 + √R * ‖weakInverse‖, by positivity, fun y hy z hz => ?_⟩
    rw [add_mul, mul_assoc]
    exact le_add_of_nonneg_of_le (by positivity) ((hy.1.slope_sup (hm hz)).trans
      (mul_le_mul_of_nonneg_left hy.bound (Real.sqrt_nonneg _)))
  · exact second_bound ha
  · exact third_bound ha

def valueV (z : ℝ) (hz : z ∈ Icc 0 R) : V →L[ℂ] ℂ :=
  (bendEval z hz).comp V.subtypeL

theorem InV.eval_value (hy : InV y) (hz : z ∈ Icc 0 R) :
    valueV z hz (inV y) = y z := hy.profile hz

def slopeV (z : ℝ) (hz : z ∈ Icc 0 R) : V →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => dz 1 (profileV u) z
      map_add' := fun u v =>
        (dz_congr 1 (profileV_add u v) hz).trans
          ((profileV_in u).slope_add (profileV_in v) hz)
      map_smul' := fun s v =>
        (dz_congr 1 (profileV_smul s v) hz).trans
          ((profileV_in v).slope_smul s hz) }
    (√z) (by
      intro u
      have h := (profileV_in u).slope_bound hz
      rw [profileV_second] at h
      exact h)

theorem InV.eval_slope (hy : InV y) (hz : z ∈ Icc 0 R) :
    slopeV z hz (inV y) = dz 1 y z := dz_congr 1 hy.profile hz

def inverseJet (j : ℕ) (hj : j < 4) (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ := by
  let a := z/2
  have ha : a ∈ Ioo 0 R := ⟨half_pos hz.1, (half_lt_self hz.1).trans_le hz.2⟩
  have hz' : z ∈ Icc a R := ⟨(half_lt_self hz.1).le,hz.2⟩
  exact LinearMap.mkContinuous
    { toFun := fun f => dz j (solve f) z
      map_add' := fun f g =>
        (dz_congr j (solve_add f g) (Ioc_subset_Icc_self hz)).trans
          ((solve_in f).jet_add (solve_in g) hj hz)
      map_smul' := fun s f =>
        (dz_congr j (solve_smul s f) (Ioc_subset_Icc_self hz)).trans
          ((solve_in f).jet_smul s hj hz) }
    (Classical.choose (local_bound ha hj)) (by
      intro f
      have h := (Classical.choose_spec (local_bound ha hj)).2 _ (solve_in f) z hz'
      rw [solve_B] at h
      exact h)

theorem InD.eval_jet (hy : InD y) (hj : j < 4) (hz : z ∈ Ioc 0 R) :
    inverseJet j hj z hz (B y) = dz j y z :=
  dz_congr j hy.solve_eq (Ioc_subset_Icc_self hz)

end ThinFilm
