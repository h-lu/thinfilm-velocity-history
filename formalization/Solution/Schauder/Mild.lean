module

public import Solution.Schauder.Kernel

/-! Mild identities after applying B⁻¹. This avoids splitting the
nonintegrable operator D at a zero lag. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

theorem cts_dx {F : Type} [NormedAddCommGroup F] {a b : ℝ} {f : ℝ → F}
    (h : ContinuousOn f (Icc a b)) : Integrable f (dx a b) :=
  (memLp_cts h).integrable (by norm_num)

namespace Schauder
open Sector
variable {α T t r s h : ℝ} {f : ℝ → X}

def kernel (f : ℝ → X) (t r : ℝ) := S r (f (t-r))
def term (f : ℝ → X) (t h : ℝ) := ∫ r, kernel f t r ∂dx 0 h

theorem S_int (hh : 0 ≤ h) (x : X) :
    (∫ r, S r x ∂dx 0 h) = inverseX (x - S h x) := by
  rw [← integral_dx hh]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh
    (strong (inverseX x)).continuousOn (f' := fun r => - S r x)
    (fun _ hr => on_inverse hr.1 x) ((strong x).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,S_zero,one_apply_eq_self,← op_eval,(S_comm _).symm.eq,op_eval] at he
  rw [map_sub]
  exact neg_injective (he.trans (neg_sub _ _).symm)

theorem inverse_comm (t : ℝ) (x : X) : inverseX (S t x) = S t (inverseX x) :=
  congrArg (fun L : Op => L x) (S_comm t).eq

variable (hf : HolderPath 0 α (Icc 0 T) f) (ht : t ∈ Icc 0 T)
include hf ht

theorem kernel_cts : ContinuousOn (kernel f t) (Icc 0 t) :=
  strong_apply (hf.1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hr => lag ht.2 le_rfl hr)) continuousOn_id

theorem kernel_int (hh : h ∈ Icc 0 t) : Integrable (kernel f t) (dx 0 h) :=
  cts_dx ((kernel_cts hf ht).mono (Icc_subset_Icc_right hh.2))

theorem part_mild (hα : 0 < α) (hh : h ∈ Icc 0 t) : inverseX (part f t h) = term f t h := by
  have he : inverseX (q f t h) = term f t h - inverseX (f t - S h (f t)) := by
    rw [q,← inverseX.integral_comp_comm (short hf ht hα hh).1,term,← S_int hh.1,
      ← integral_sub (kernel_int hf ht hh) (cts_dx (strong (f t)).continuousOn)]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 h] with r hr
    rw [delta,← op_eval,SD hr.1,map_sub]
    rfl
  rw [part,map_add,he,add_sub_cancel]

theorem full_mild (hα : 0 < α) : inverseX (full f t) = term f t t :=
  part_mild hf ht hα (right_mem_Icc.mpr ht.1)

theorem tail (hs : 0 ≤ s) (hh : 0 ≤ h) (he : t = h+s) :
    (∫ r, kernel f t r ∂dx h t) = S h (term f s s) := by
  have hs' : s ∈ Icc 0 T := ⟨hs,by linarith [ht.2]⟩
  have hu : h ≤ t := by linarith
  have hi := kernel_int hf hs' (right_mem_Icc.mpr hs)
  rw [term,← (S h).integral_comp_comm hi,← integral_dx hu,← integral_dx hs,he]
  have hx := intervalIntegral.integral_comp_add_left (a := 0) (b := s) (kernel f (h+s)) h
  rw [add_zero] at hx
  rw [← hx]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs]
  intro r hr
  simp only [kernel,S_add hh hr.1,mul_apply_eq_comp,add_sub_add_left_eq_sub]

theorem increment (hα : 0 < α) (hs : 0 ≤ s) (hh : 0 ≤ h) (he : t = h+s) :
    full f t = part f t h + S h (full f s) := by
  have hs' : s ∈ Icc 0 T := ⟨hs,by linarith [ht.2]⟩
  have hh' : h ∈ Icc 0 t := ⟨hh,by linarith⟩
  apply inverseX_injective
  rw [map_add,inverse_comm,full_mild hf hs' hα,part_mild hf ht hα hh',full_mild hf ht hα,
    ← tail hf ht hs hh he]
  exact (dx_split hh' (kernel_int hf ht (right_mem_Icc.mpr ht.1))).symm

end Schauder
end ThinFilm
