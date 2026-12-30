module

public import Solution.Schauder.Power

/-! Semigroup estimates for shifted convolutions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
namespace Sector
variable {s t : ℝ}

theorem S_bound (s : ℝ) (x : X) : ‖S s x‖ ≤ ‖x‖ :=
  ((S s).le_of_opNorm_le (S_norm s) x).trans_eq (one_mul _)

theorem D_bound (ht : 0 < t) (x : X) : ‖D t x‖ ≤ cost/t * ‖x‖ :=
  (D t).le_of_opNorm_le (D_norm ht) x

theorem D_cts : ContinuousOn D (Ioi 0) :=
  fun t ht => ((analytic.deriv _ (real_mem ht)).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x := t))).neg.continuousWithinAt

theorem S_shift_est (hs : 0 ≤ s) (ht : 0 < t) (x : X) :
    ‖S s (S t x) - S t x‖ ≤ s * (cost/t * ‖x‖) := by
  have he := core_time s (D t x)
  rw [abs_of_nonneg hs,← op_eval inverseX (D t),SD ht] at he
  exact he.trans (mul_le_mul_of_nonneg_left (D_bound ht x) hs)

theorem D_shift_est (hs : 0 ≤ s) (ht : 0 < t) (x : X) :
    ‖S s (D t x) - D t x‖ ≤ (4*cost^2*s/t^2) * ‖x‖ := by
  have hh := half_pos ht
  have he : D t x = S (t/2) (D (t/2) x) := by
    simpa only [add_halves] using D_prop x _ hh _ hh
  rw [he]
  apply (S_shift_est hs hh _).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (D_bound hh x) (div_nonneg cost_pos.le hh.le)) hs).trans_eq
  field_simp; ring

theorem strong_apply {F : Type} [TopologicalSpace F] {u : F → X} {v : F → ℝ}
    {s : Set F} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => S (v x) (u x)) s := by
  intro x hx
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have hl := (strong (u x)).continuousAt.tendsto.comp (hv x hx)
  have hr := (tendsto_iff_dist_tendsto_zero.mp (hu x hx)).add
    (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [zero_add] at hr
  apply squeeze_zero (fun y => dist_nonneg) _ hr
  intro y
  apply (dist_triangle _ (S (v y) (u x)) _).trans
  exact add_le_add (by rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact S_bound _ _) le_rfl

end Sector
namespace Schauder
open Sector

variable {α T t r s h : ℝ} {f : ℝ → X}

def N (α T : ℝ) (f : ℝ → X) := ‖jet 0 α (Icc 0 T) f‖

theorem nn (α T : ℝ) (f : ℝ → X) : 0 ≤ N α T f := norm_nonneg _

def delta (f : ℝ → X) (t r : ℝ) := D r (f (t-r) - f t)
def q (f : ℝ → X) (t h : ℝ) := ∫ r, delta f t r ∂dx 0 h
def part (f : ℝ → X) (t h : ℝ) := f t - S h (f t) + q f t h
def full (f : ℝ → X) (t : ℝ) := part f t t

theorem lag (ht : t ≤ T) (hh : h ≤ t) (hr : r ∈ Icc 0 h) : t-r ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr (hr.2.trans hh),(sub_le_self _ hr.1).trans ht⟩

variable (hf : HolderPath 0 α (Icc 0 T) f) (ht : t ∈ Icc 0 T)
include hf ht

theorem difference (hr : r ∈ Icc 0 t) :
    ‖f (t-r) - f t‖ ≤ N α T f * r^α := by
  have he := hf.holder (lag ht.2 le_rfl hr) ht
  rw [iteratedDerivWithin_zero,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr.1] at he
  exact he

theorem delta_small (hr : r ∈ Ioo 0 t) :
    ‖delta f t r‖ ≤ cost * N α T f * r^(α-1) := by
  apply (D_bound hr.1 _).trans
  apply (mul_le_mul_of_nonneg_left (difference hf ht (Ioo_subset_Icc_self hr))
    (div_nonneg cost_pos.le hr.1.le)).trans_eq
  rw [Real.rpow_sub_one hr.1.ne']
  ring

theorem delta_shift (hh : 0 ≤ h) (hr : r ∈ Ioo 0 t) :
    ‖S h (delta f t r) - delta f t r‖ ≤ 4*cost^2*N α T f * h * r^(α-2) := by
  have hp := hr.1
  apply (D_shift_est hh hp _).trans
  apply (mul_le_mul_of_nonneg_left (difference hf ht (Ioo_subset_Icc_self hr))
    (by positivity : 0 ≤ 4*cost^2*h/r^2)).trans_eq
  rw [Real.rpow_sub hp,Real.rpow_two]
  ring

theorem delta_cts :
    ContinuousOn (delta f t) (Ioo 0 t) := by
  apply (D_cts.mono Ioo_subset_Ioi_self).clm_apply
  exact (hf.1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hr => lag ht.2 le_rfl (Ioo_subset_Icc_self hr))).sub continuousOn_const

theorem short (hα : 0 < α) (hh : h ∈ Icc 0 t) :
    Integrable (delta f t) (dx 0 h) ∧
      (∫ r, ‖delta f t r‖ ∂dx 0 h) ≤ cost*N α T f / α * h^α := by
  have hm : Ioo 0 h ⊆ Ioo 0 t := Ioo_subset_Ioo le_rfl hh.2
  exact short_bound hα hh.1 (((delta_cts hf ht).mono hm).aestronglyMeasurable
    measurableSet_Ioo) (fun _ hr => delta_small hf ht (hm hr))

theorem q_bound (hα : 0 < α) (hh : h ∈ Icc 0 t) :
    ‖q f t h‖ ≤ cost*N α T f / α * h^α :=
  (norm_integral_le_integral_norm _).trans (short hf ht hα hh).2

end Schauder
end ThinFilm
