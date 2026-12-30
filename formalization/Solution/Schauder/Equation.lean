module

public import Solution.Schauder.Average

/-! From the mild formula to the differential equation at all times.
The initial right derivative, the terminal left derivative and uniqueness
are in the pivot norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Schauder
open Sector
variable {α T s t : ℝ} {f g z : ℝ → X}

/-- Here z denotes B times the solution. -/
def Equation (T : ℝ) (f z : ℝ → X) :=
  z 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => inverseX (z s))
    (f t - z t) (Icc 0 T) t

section
variable (hf : HolderPath 0 α (Icc 0 T) f) (hα : α ∈ Ioo 0 1) (h0 : f 0 = 0)
include hf hα

theorem right (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => inverseX (full f r)) (f s - full f s) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s),sub_eq_add_neg]
  apply ((average hf hs).add (strong_right (full f s) s)).congr'
  filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
  have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1.le,ht.2.le⟩
  have hh := sub_pos.mpr ht.1
  rw [slope_def_module,increment hf ht' hα.1 hs.1 hh.le (sub_add_cancel t s).symm,
    map_add,part_mild hf ht' hα.1 ⟨hh.le,sub_le_self _ hs.1⟩,
    inverse_comm,add_sub_assoc,smul_add]

include h0

theorem integral_identity (ht : t ∈ Icc 0 T) :
    primitive 0 (f - full f) t = inverseX (full f t) := by
  have hT := ht.1.trans ht.2
  have hc := (full_holder hf hα h0 hT).1.1.continuousOn
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := (hf.1.continuousOn.sub hc).mono hsub
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (inverseX.continuous.comp_continuousOn (hc.mono hsub)) (f' := f - full f)
    (fun s hs => right hf hα ⟨hs.1.le,hs.2.trans_le ht.2⟩) (hi.intervalIntegrable_of_Icc ht.1)
  rw [Function.comp_apply,Function.comp_apply,full_zero,map_zero,sub_zero] at he
  exact he

theorem equation : Equation T f (full f) := by
  refine ⟨full_zero _,fun t ht => ?_⟩
  have hc := (full_holder hf hα h0 (ht.1.trans ht.2)).1.1.continuousOn
  apply (primitive_deriv (hf.1.continuousOn.sub hc) ht).congr
  · exact fun _ hs => (integral_identity hf hα h0 hs).symm
  exact (integral_identity hf hα h0 ht).symm

end

theorem homogeneous (h : Equation T 0 z) : EqOn z 0 (Icc 0 T) := by
  let y := fun t => inverseX (z t)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt y (-(z t)) t := by
    have he := h.2 t (Ioo_subset_Icc_self ht)
    rw [Pi.zero_apply,zero_sub] at he
    exact he.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have ha : AntitoneOn (fun t => ‖y t‖ ^ 2) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (show ContinuousOn y (Icc 0 T) from fun t ht =>
        (h.2 t ht).continuousWithinAt).norm.pow _
    · rw [interior_Icc]
      exact fun _ ht => (pivot_norm_sq_d (hd _ ht)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro r hr
    rw [(pivot_norm_sq_d (hd r hr)).deriv,inner_neg_right,Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (inverse_pos _))
  intro t ht
  have hb := ha (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [y,h.1,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hb
  apply inverseX_injective
  rw [Pi.zero_apply,map_zero]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (inverseX (z t))])

theorem Equation.unique (h : Equation T f z) (h' : Equation T f g) :
    EqOn z g (Icc 0 T) := by
  have hz : Equation T 0 (z-g) := by
    refine ⟨by rw [Pi.sub_apply,h.1,h'.1,sub_self],fun r hr => ?_⟩
    simp only [Pi.sub_apply,map_sub]
    exact ((h.2 r hr).sub (h'.2 r hr)).congr_deriv (by simp only [Pi.zero_apply]; abel)
  exact fun t ht => sub_eq_zero.mp (homogeneous hz ht)

end ThinFilm.Schauder
