module

public import Solution.Domain.Integration

/-! Tests whose curvature is supported to the right of a positive
cutoff. The value at R is exactly one linear moment of that curvature. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b c z : ℝ} {p v : Profile}

/-- Affine kernel in the double integral formula. -/
def arm (b : ℝ) (z : ℝ) : ℂ := (b : ℂ) - z

theorem arm_link (a b : ℝ) : HOne a b (arm b) (fun _ => -1) := by
  have h : ContDiffOn ℝ 1 (arm b) (uIcc a b) :=
    contDiffOn_const.sub Complex.ofRealCLM.contDiff.contDiffOn
  refine ⟨h.absolutelyContinuousOnInterval, .of_forall fun x => ?_, memLp_const _⟩
  exact (Complex.ofRealCLM.hasDerivAt.const_sub (b : ℂ)).congr_deriv (by simp)

theorem arm_cts (b : ℝ) : Continuous (arm b) :=
  continuous_const.sub Complex.continuous_ofReal

theorem arm_mem (a b : ℝ) : MemLp (arm b) 2 (dx a b) :=
  memLp_cts (arm_cts b).continuousOn

theorem endpoint_moment (hab : a ≤ b) (hp : MemLp p 2 (dx a b)) :
    bend a p b = ∫ z, p z * conj (arm b z) ∂dx a b := by
  have he := (HOne.antideriv hab hp).pair (arm_link a b) hab
  simp only [arm, sub_self, primitive_self, map_zero, mul_zero, zero_mul,
    map_neg, map_one, mul_neg, mul_one, integral_neg] at he
  rw [bend, primitive, integral_dx hab]
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)).symm

def truncate (a : ℝ) (p : Profile) : Profile := (Ioo a R).indicator p

theorem truncate_lp (ha : 0 ≤ a) (hp : MemLp p 2 (dx a R)) :
    MemLp (truncate a p) 2 (dx 0 R) := by
  rw [truncate, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, dx,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha (le_refl R))]
  exact hp

theorem truncate_left (a : ℝ) (p : Profile) : truncate a p =ᵐ[dx 0 a] 0 := by
  filter_upwards [dx_ae 0 a] with z hz
  exact indicator_of_notMem (fun h : z ∈ Ioo a R => hz.2.not_gt h.1) p

theorem truncate_right (a : ℝ) (p : Profile) : truncate a p =ᵐ[dx a R] p := by
  filter_upwards [dx_ae a R] with z hz using indicator_of_mem hz p

theorem primitive_zero_left (hp : p =ᵐ[dx 0 a] 0) :
    EqOn (primitive 0 p) 0 (Icc 0 a) := by
  intro x hx
  rw [primitive_congr hp hx]
  simp [primitive]

theorem bend_zero_left (hp : p =ᵐ[dx 0 a] 0) : EqOn (bend 0 p) 0 (Icc 0 a) :=
  primitive_zero_left ((dx_ae 0 a).mono fun _ hz => primitive_zero_left hp (Ioo_subset_Icc_self hz))

theorem truncate_moment (ha : a ∈ Ioo 0 R) (hp : MemLp p 2 (dx a R)) :
    bend 0 (truncate a p) R = bend a p R := by
  have hi := truncate_lp ha.1.le hp
  have hj : Integrable (fun z => truncate a p z * conj (arm R z)) (dx 0 R) :=
    hi.integrable_mul (arm_mem 0 R).star
  rw [endpoint_moment length_pos.le hi, endpoint_moment ha.2.le hp,
    ← dx_split (Ioo_subset_Icc_self ha) hj]
  have he : (∫ z, truncate a p z * conj (arm R z) ∂dx 0 a) = 0 := by
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := dx 0 a)]
    apply integral_congr_ae
    filter_upwards [truncate_left a p] with z hz
    simp only [hz, Pi.zero_apply, zero_mul]
  rw [he, zero_add]
  apply integral_congr_ae
  filter_upwards [truncate_right a p] with z hz
  rw [hz]

def VanishesTo (a : ℝ) (v : Profile) : Prop :=
  EqOn v 0 (Icc 0 a) ∧ EqOn (dz 1 v) 0 (Icc 0 a) ∧ dz 2 v =ᵐ[dx 0 a] 0

theorem VanishesTo.of_curve (hv : InV v) (ha : a ∈ Icc 0 R) (he : dz 2 v =ᵐ[dx 0 a] 0) :
    VanishesTo a v := by
  have hs := Icc_subset_Icc (le_refl 0) ha.2
  exact ⟨(hv.bend_eq.mono hs).trans (bend_zero_left he),
    (hv.slope.mono hs).trans (primitive_zero_left he), he⟩

theorem VanishesTo.mono (hv : VanishesTo a v) (h : c ≤ a) : VanishesTo c v :=
  ⟨hv.1.mono (Icc_subset_Icc le_rfl h), hv.2.1.mono (Icc_subset_Icc le_rfl h),
   hv.2.2.filter_mono (ae_mono (dx_le le_rfl h))⟩

theorem test_of_curvature (ha : a ∈ Ioo 0 R) (hp : MemLp p 2 (dx a R))
    (he : (∫ z, p z * conj (arm R z) ∂dx a R) = 0) :
    ∃ v, InV v ∧ VanishesTo a v ∧ dz 2 v =ᵐ[dx a R] p := by
  have h := truncate_lp ha.1.le hp
  have hb := bend_inV h ((truncate_moment ha hp).trans ((endpoint_moment ha.2.le hp).trans he))
  have hd := bend_second h
  refine ⟨_, hb, VanishesTo.of_curve hb (Ioo_subset_Icc_self ha) ?_, ?_⟩
  · exact (hd.filter_mono (ae_mono (dx_le le_rfl ha.2.le))).trans (truncate_left ..)
  · exact (hd.filter_mono (ae_mono (dx_le ha.1.le le_rfl))).trans (truncate_right ..)

end ThinFilm
