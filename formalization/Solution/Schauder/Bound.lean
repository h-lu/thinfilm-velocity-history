module

public import Solution.Schauder.Shift

/-! The global estimate in the prescribed Hölder norm, including time zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F} {J : Set ℝ} {α T C : ℝ}

omit [NormedSpace ℝ F] in
theorem modulus_continuous (hα : 0 < α)
    (hb : ∀ t ∈ J, ∀ s ∈ J, ‖f t - f s‖ ≤ C * |t-s|^α) : ContinuousOn f J := by
  intro s hs
  have hc : Continuous (fun t : ℝ => C * |t-s|^α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const fun _ => Or.inr hα.le)
  have h := hc.continuousWithinAt (s := J) (x := s)
  rw [ContinuousWithinAt,sub_self,abs_zero,Real.zero_rpow hα.ne',mul_zero] at h
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dist_eq_norm]
  exact hb t ht s hs

theorem HolderPath.of_zero (hα : 0 < α) (hC : 0 ≤ C) (hT : 0 ≤ T) (h0 : f 0 = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s < t → ‖f t - f s‖ ≤ C * (t-s)^α) :
    HolderPath 0 α (Icc 0 T) f ∧ ‖jet 0 α (Icc 0 T) f‖ ≤ (1+T^α)*C := by
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖f t - f s‖ ≤ C * |t-s|^α := by
    rcases lt_trichotomy s t with h|rfl|h
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact hb _ ht _ hs h
    · rw [sub_self,norm_zero]; positivity
    · rw [norm_sub_rev,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
      exact hb _ hs _ ht h
  apply HolderPath.of_bounds
  · rw [Nat.cast_zero,contDiffOn_zero]
    exact modulus_continuous hα hv
  · positivity
  · intro j hj s hs
    have he := hv s hs 0 (left_mem_Icc.mpr hT)
    rw [h0,sub_zero,sub_zero,abs_of_nonneg hs.1] at he
    rw [Nat.eq_zero_of_le_zero hj,iteratedDerivWithin_zero,mul_comm (1+T^α)]
    exact he.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hs.1 hs.2 hα.le).trans
      (le_add_of_nonneg_left zero_le_one)) hC)
  intro t ht s hs
  rw [iteratedDerivWithin_zero]
  exact (hv _ ht _ hs).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC (le_add_of_nonneg_right (by positivity))) (by positivity))

namespace Schauder
open Sector
variable {g : ℝ → X} {s t : ℝ}

def regularCost (α : ℝ) := 2 + cost/α + (2+cost) + qCost α

theorem cost_good (hα : α ∈ Ioo 0 1) : 0 < regularCost α := by
  have ha := hα.1
  have hb := sub_pos.mpr hα.2
  have hc := cost_pos
  unfold regularCost qCost
  positivity

@[simp] theorem full_zero (g : ℝ → X) : full g 0 = 0 := by
  simp [full,part,q,dx]

variable (hg : HolderPath 0 α (Icc 0 T) g) (hα : α ∈ Ioo 0 1) (h0 : g 0 = 0)
include hg hα h0

theorem full_difference (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hst : s < t) :
    ‖full g t - full g s‖ ≤ regularCost α * N α T g * (t-s)^α := by
  let h := t-s
  have hh : 0 < h := sub_pos.mpr hst
  have he : t = h + s := (sub_add_cancel t s).symm
  have hid : full g t - full g s =
      (g t - g s - S h (g t - g s)) + q g t h -
        (S h (S s (g s)) - S s (g s)) + (S h (q g s s) - q g s s) := by
    rw [increment hg ht hα.1 hs.1 hh.le he]
    simp only [full,part,map_add,map_sub]
    abel
  have hb := hg.holder ht hs
  rw [iteratedDerivWithin_zero,abs_of_pos hh] at hb
  have he' : ‖g t - g s - S h (g t - g s)‖ ≤ 2 * (N α T g * h^α) := by
    rw [norm_sub_rev]
    exact (crude _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  apply (add_le_add (add_le_add ((norm_add_le _ _).trans (add_le_add he'
    (q_bound hg ht hα.1 ⟨hh.le,by unfold h; linarith [hs.1]⟩))) (S_shift hg hs hα h0 hh))
    (q_shift hg hs hα hh)).trans_eq
  unfold regularCost h
  ring

theorem full_holder (hT : 0 ≤ T) :
    HolderPath 0 α (Icc 0 T) (full g) ∧
      N α T (full g) ≤ (1+T^α) * (regularCost α*N α T g) :=
  HolderPath.of_zero hα.1 (mul_nonneg (cost_good hα).le (nn _ _ _)) hT (full_zero _)
    (fun _ ht _ hs => full_difference hg hα h0 ht hs)

end Schauder
end ThinFilm
