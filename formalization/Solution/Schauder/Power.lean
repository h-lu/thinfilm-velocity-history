module

public import Solution.Singular
public import Solution.Coordinates

/-! Separate integrable powers on either side of the increment length.
The constants retain their dependence on both α and 1−α. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Schauder
variable {α a b C : ℝ}

theorem at_zero (hα : 0 < α) (hb : 0 ≤ b) :
    Integrable (fun r => r^(α-1)) (dx 0 b) ∧
      (∫ r, r^(α-1) ∂dx 0 b) = b^α/α := by
  have h : -1 < α - 1 := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' h),?_⟩
  rw [← integral_dx hb,integral_rpow (.inl h),sub_add_cancel,Real.zero_rpow hα.ne',sub_zero]

theorem away (hα : α < 1) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun r => r^(α-2)) (dx a b) ∧
      (∫ r, r^(α-2) ∂dx a b) ≤ a^(α-1)/(1-α) := by
  have hn : 0 ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow (.inr hn)),?_⟩
  rw [← integral_dx hab,integral_rpow (.inr ⟨by linarith,hn⟩),
    show α-2+1 = -(1-α) by ring,div_neg,← neg_div,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) _)) (sub_nonneg.mpr hα.le)

variable {F : Type} [NormedAddCommGroup F] {f : ℝ → F}

theorem short_bound (hα : 0 < α) (hb : 0 ≤ b)
    (hf : AEStronglyMeasurable f (dx 0 b))
    (hu : ∀ r ∈ Ioo 0 b, ‖f r‖ ≤ C * r^(α-1)) :
    Integrable f (dx 0 b) ∧ (∫ r, ‖f r‖ ∂dx 0 b) ≤ C / α * b^α := by
  have ha := (at_zero hα hb).1.const_mul C
  have hm := (dx_ae 0 b).mono hu
  have hi : Integrable f (dx 0 b) := ha.mono' hf hm
  refine ⟨hi,(integral_mono_ae hi.norm ha hm).trans_eq ?_⟩
  rw [integral_const_mul,(at_zero hα hb).2]
  ring

theorem long_bound (hα : α < 1) (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hi : Integrable f (dx a b)) (hu : ∀ r ∈ Ioo a b, ‖f r‖ ≤ C*a * r^(α-2)) :
    (∫ r, ‖f r‖ ∂dx a b) ≤ C / (1-α) * a^α := by
  have ht := away hα ha hab
  apply (integral_mono_ae hi.norm (ht.1.const_mul (C*a)) ((dx_ae _ _).mono hu)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC ha.le)).trans_eq
  rw [Real.rpow_sub_one ha.ne']
  field_simp

end ThinFilm.Schauder
