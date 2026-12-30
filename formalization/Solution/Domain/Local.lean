module

public import Solution.Domain.Tests

/-! Localization of the weak equation. Only the *sum* of the two terms of
B is required to belong to X. Division by H³ is performed away from zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b : ℝ} {f : X} {y v p : Profile}

theorem memLp_infty_cts (hp : ContinuousOn p (Icc a b)) : MemLp p ∞ (dx a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact memLp_top_of_bound ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ((dx_ae _ _).mono fun z hz => hC z (Ioo_subset_Icc_self hz))

def fourthRhs (y : Profile) (f : X) : Profile :=
  fun z => (f z - 2 * dz 1 y z) / (H z : ℂ) ^ 3

theorem fourthRhs_mem (hy : InV y) (f : X) (ha : a ∈ Ioo 0 R) :
    MemLp (fourthRhs y f) 2 (dx a R) := by
  have h := ((X_flat (Lp.memLp f)).sub (hy.slope_mem.const_smul (2 : ℂ))).mono_measure
    (dx_le ha.1.le (le_refl R))
  have hk := memLp_infty_cts (wave_inv_cube_cts.mono (Icc_subset_Ioc ha.1 le_rfl))
  unfold fourthRhs
  simp only [div_eq_mul_inv]
  exact h.mul hk

theorem fourthRhs_iff {z : ℝ} (hz : z ∈ Ioo 0 R) :
    dz 4 y z = fourthRhs y f z ↔ Bexpr y z = f z := by
  rw [fourthRhs, eq_div_iff (pow_ne_zero _ (wave_complex_ne (Ioo_subset_Ioc_self hz))),
    Bexpr, eq_sub_iff_add_eq, mul_comm (dz 4 y z)]

def defectPair (y v : Profile) (f : X) (z : ℝ) : ℂ :=
  dz 2 y z * conj (dz 2 v z) + 2 * drift y v z - f z * conj (v z) / (H z : ℂ)^3

theorem defectPair_integrable (hy : InV y) (hv : InV v) (f : X) :
    Integrable (defectPair y v f) (dx 0 R) :=
  ((curvature_integrable hy hv).add ((drift_integrable hy hv).const_mul 2)).sub
    (weight_product hv.memX (Lp.memLp f))

theorem defectPair_integral (hy : InV y) (hv : InV v) (f : X) :
    (∫ z, defectPair y v f z ∂dx 0 R) = form y v - inner ℂ (inX v) f := by
  have hi := curvature_integrable hy hv
  have hj := (drift_integrable hy hv).const_mul 2
  have hk := weight_product hv.memX (Lp.memLp f)
  have he := inX_inner hv.memX (Lp.memLp f)
  rw [inX_repr] at he
  unfold defectPair
  have hij : Integrable (fun z => dz 2 y z * conj (dz 2 v z) + 2 * drift y v z) (dx 0 R) := hi.add hj
  rw [integral_sub hij hk, integral_add hi hj, integral_const_mul, he]
  rfl

theorem weak_local_iff (hy : InV y) (hv : InV v) (f : X)
    (ha : a ∈ Ioo 0 R) (h₀ : VanishesTo a v) :
    form y v = inner ℂ (inX v) f ↔
      (∫ z, dz 2 y z * conj (dz 2 v z) ∂dx a R) =
      (∫ z, fourthRhs y f z * conj (v z) ∂dx a R) := by
  have hj : Integrable (fun z => fourthRhs y f z * conj (v z)) (dx a R) :=
    (fourthRhs_mem hy f ha).integrable_mul
    ((memLp_cts hv.cts).mono_measure (dx_le ha.1.le (le_refl R))).star
  have hi := (curvature_integrable hy hv).mono_measure (dx_le ha.1.le (le_refl R))
  have hleft : (∫ z, defectPair y v f z ∂dx 0 a) = 0 := by
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := dx 0 a)]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 a, h₀.2.2] with z hz he
    simp only [defectPair, drift, he, h₀.1 (Ioo_subset_Icc_self hz), Pi.zero_apply,
      map_zero, mul_zero, zero_div, add_zero, sub_zero]
  have hright : (∫ z, defectPair y v f z ∂dx a R) =
      (∫ z, dz 2 y z * conj (dz 2 v z) ∂dx a R) -
      (∫ z, fourthRhs y f z * conj (v z) ∂dx a R) := by
    rw [← integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with z
    change defectPair y v f z = dz 2 y z * conj (dz 2 v z) - fourthRhs y f z * conj (v z)
    unfold defectPair drift fourthRhs
    ring
  rw [← sub_eq_zero, ← defectPair_integral hy hv,
    ← dx_split (Ioo_subset_Icc_self ha) (defectPair_integrable hy hv f), hleft, zero_add,
    hright, sub_eq_zero]

end ThinFilm
