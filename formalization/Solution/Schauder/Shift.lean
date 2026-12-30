module

public import Solution.Schauder.Mild

/-! The short and long lag pieces of the translated response. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Schauder
open Sector
variable {α T t h : ℝ} {f : ℝ → X}

theorem crude (h : ℝ) (x : X) : ‖S h x - x‖ ≤ 2 * ‖x‖ := by
  rw [two_mul]
  exact norm_sub_le_of_le (S_bound _ _) le_rfl

def qCost (α : ℝ) := 2*cost/α + 4*cost^2/(1-α)

variable (hf : HolderPath 0 α (Icc 0 T) f) (ht : t ∈ Icc 0 T) (hα : α ∈ Ioo 0 1)
include hf ht hα

theorem q_shift (hh : 0 < h) :
    ‖S h (q f t t) - q f t t‖ ≤ qCost α * N α T f * h^α := by
  have hn := nn α T f
  have ha := hα.1
  have hb := sub_pos.mpr hα.2
  have hc := cost_pos
  rw [qCost,add_mul,add_mul]
  rcases le_or_gt t h with hh'|hh'
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (crude h _).trans
    apply (mul_le_mul_of_nonneg_left (q_bound hf ht ha (right_mem_Icc.mpr ht.1))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc, show 2 * (cost*N α T f/α) = 2*cost/α*N α T f by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 hh' ha.le) (by positivity)
  have hi := (short hf ht ha (right_mem_Icc.mpr ht.1)).1
  have hr := hi.mono_measure (dx_le hh.le le_rfl)
  rw [q,← dx_split (show h ∈ Icc 0 t from ⟨hh.le,hh'.le⟩) hi,map_add,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (crude h _).trans
    exact (mul_le_mul_of_nonneg_left (q_bound hf ht ha ⟨hh.le,hh'.le⟩)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [← (S h).integral_comp_comm hr,← integral_sub ((S h).integrable_comp hr) hr,
    div_mul_eq_mul_div _ (1-α)]
  apply (norm_integral_le_integral_norm _).trans
  apply long_bound hα.2 hh hh'.le (by positivity) (((S h).integrable_comp hr).sub hr)
  intro r hr'
  exact delta_shift hf ht hh.le ⟨hh.trans hr'.1,hr'.2⟩

theorem S_shift (h0 : f 0 = 0) (hh : 0 < h) :
    ‖S h (S t (f t)) - S t (f t)‖ ≤ (2 + cost) * N α T f * h^α := by
  have hn := nn α T f
  have hc := cost_pos
  have hf' : ‖f t‖ ≤ N α T f * t^α := by
    have he := hf.holder ht (left_mem_Icc.mpr (ht.1.trans ht.2))
    rw [iteratedDerivWithin_zero,h0,sub_zero,sub_zero,abs_of_nonneg ht.1] at he
    exact he
  rw [add_mul,add_mul]
  rcases le_or_gt t h with h'|h'
  · refine le_add_of_le_of_nonneg ((crude _ _).trans ?_) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((S_bound t _).trans (hf'.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 h' hα.1.le) hn))) (by norm_num)
  have hp := hh.trans h'
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    _ ≤ h * (cost/t * ‖f t‖) := S_shift_est hh.le hp _
    _ ≤ h * (cost/t * (N α T f * t^α)) := by gcongr
    _ = cost * N α T f * h * t^(α-1) := by rw [Real.rpow_sub_one hp.ne']; ring
    _ ≤ cost * N α T f * h * h^(α-1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh h'.le (sub_nonpos.mpr hα.2.le)) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one hh.ne']; field_simp

end ThinFilm.Schauder
