module

public import Solution.Trace.Improvement

/-! Quantitative convergence of the linear part of the cubic quotient.
The modulus depends on the neighborhood, independently of the data. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

variable {b z L : ℝ} {y : Profile}

def modulus (h : Zone b) (z : ℝ) :=
  (4 * remainderCost h + 64) / K z + |sensitivity z - 1| * c₂ h

theorem modulus_limit (h : Zone b) : Tendsto (modulus h) (𝓝[>] 0) (𝓝 0) := by
  have he := (K_top.const_div_atTop (4 * remainderCost h + 64)).add
    ((sensitivity_limit.sub_const 1).abs.mul_const (c₂ h))
  unfold modulus
  simpa only [sub_self, abs_zero, zero_mul, add_zero] using he

theorem scaled_error (b z : ℝ) (y : Profile) :
    scaled y z - intercept b y =
    (factor z : ℂ) * (dz 1 y z - (φ₂ z : ℂ) * A₂ y z) -
    (sensitivity z : ℂ) * (A₂ y z + intercept b y) +
    ((sensitivity z - 1 : ℝ) : ℂ) * intercept b y := by
  rw [scaled_eq, sensitivity_eq]
  push_cast
  ring

theorem Forcing.scaled_outer (h : Forcing 6 b L y) (hz : z ∈ Ioo 0 b) :
    ‖(factor z : ℂ) * (dz 1 y z - (φ₂ z : ℂ) * A₂ y z)‖ ≤
      4 * remainderCost h.zone * L / K z := by
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hz.1
  have hL := h.nonneg
  have hr := remainderCost_pos h.zone
  rw [norm_mul, Complex.norm_of_nonneg hs.factor_nn]
  apply (mul_le_mul hs.factor_bound (h.outer (by decide) hz) (norm_nonneg _) (by positivity)).trans
  calc
    _ = 4 * remainderCost h.zone * L / K z^4 := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hk
      simpa only [pow_one] using pow_le_pow_right₀ hs.k1 (show 1 ≤ 4 by decide)

theorem Forcing.rate (h : Forcing 6 b L y) (hz : z ∈ Ioo 0 b) :
    ‖scaled y z - intercept b y‖ ≤ modulus h.zone z * L := by
  rw [scaled_error]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have h₂ : ‖(sensitivity z : ℂ) * (A₂ y z + intercept b y)‖ ≤ 8 * (8 * L / K z) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hs.sensitivity_bound (h.middle6 hz) (norm_nonneg _) (by norm_num)
  have h₃ : ‖((sensitivity z - 1 : ℝ) : ℂ) * intercept b y‖ ≤ |sensitivity z-1| * (c₂ h.zone * L) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.intercept_bound (abs_nonneg _)
  refine (add_le_add (add_le_add (h.scaled_outer hz) h₂) h₃).trans_eq ?_
  unfold modulus
  ring

theorem Forcing.limit (h : Forcing 6 b L y) :
    Tendsto (scaled y) (𝓝[>] 0) (𝓝 (intercept b y)) := by
  have he := (modulus_limit h.zone).mul_const L
  rw [zero_mul] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact .of_forall fun _ => norm_nonneg _
  filter_upwards [Ioo_mem_nhdsGT h.zone.1] with z hz using h.rate hz

end ThinFilm.Modes
