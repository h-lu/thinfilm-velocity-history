module

public import Solution.Trace.MiddleMode

/-! The two spatial improvements for the derivative of the excess
mass. The estimates are linear in the source and graph bounds. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

variable {b z L : ℝ} {y : Profile}

def improveCost (h : Zone b) := remainderCost h + 2*c₂ h
def finalCost (h : Zone b) := remainderCost h + 2*(c₂ h + 8)
theorem improveCost_pos (h : Zone b) : 0 < improveCost h := by
  unfold improveCost c₂
  have hr := remainderCost_pos h
  positivity

theorem finalCost_pos (h : Zone b) : 0 < finalCost h := by
  unfold finalCost c₂
  have hr := remainderCost_pos h
  positivity

theorem Forcing.improve (h : Forcing 4 b L y) (hz : z ∈ Ioo 0 b) :
    ‖dz 1 y z‖ ≤ improveCost h.zone * L * z / K z := by
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hz.1
  have hL := h.nonneg
  have hr := remainderCost_pos h.zone
  have hK : K z ≤ K z^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs.k1 (show 1 ≤ 4 by decide)
  calc
    _ ≤ ‖dz 1 y z - (φ₂ z : ℂ) * A₂ y z‖ + ‖(φ₂ z : ℂ) * A₂ y z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ remainderCost h.zone * L * z / K z + 2*z/K z^2 * (c₂ h.zone * L * K z) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add ((h.outer (by decide) hz).trans
        (div_le_div_of_nonneg_left (by positivity) hk hK))
        (mul_le_mul hs.φ₂_bound (h.middle4 hz) (norm_nonneg _) (by positivity))
    _ = _ := by rw [improveCost]; field_simp

theorem Forcing.middle6_bound (h : Forcing 6 b L y) (hz : z ∈ Ioo 0 b) :
    ‖A₂ y z‖ ≤ (c₂ h.zone + 8) * L := by
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hL := h.nonneg
  calc
    _ ≤ ‖A₂ y z + intercept b y‖ + ‖intercept b y‖ := by
      simpa only [sub_neg_eq_add, norm_neg] using
        (norm_le_norm_sub_add (A₂ y z) (-intercept b y))
    _ ≤ 8 * L + c₂ h.zone * L :=
      add_le_add ((h.middle6 hz).trans (div_le_self (by positivity) hs.k1)) h.intercept_bound
    _ = _ := by ring

theorem Forcing.final_height (h : Forcing 6 b L y) (hz : z ∈ Ioo 0 b) :
    ‖dz 1 y z‖ ≤ finalCost h.zone * L * z / K z^2 := by
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hz.1
  have hL := h.nonneg
  have hr := remainderCost_pos h.zone
  calc
    _ ≤ ‖dz 1 y z - (φ₂ z : ℂ) * A₂ y z‖ + ‖(φ₂ z : ℂ) * A₂ y z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ remainderCost h.zone * L * z / K z^2 + 2*z/K z^2 * ((c₂ h.zone + 8)*L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add ((h.outer (by decide) hz).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hs.k1 (by decide))))
        (mul_le_mul hs.φ₂_bound (h.middle6_bound hz) (norm_nonneg _) (by positivity))
    _ = _ := by rw [finalCost]; ring

def factor (z : ℝ) : ℝ := H z^2 / z^3
def scaled (y : Profile) (z : ℝ) := (H z : ℂ)^2 * dz 1 y z / (z : ℂ)^3

theorem Size.factor_nn (h : Size z) : 0 ≤ factor z :=
  div_nonneg (sq_nonneg _) (pow_nonneg h.pos.le _)

theorem Size.factor_bound (h : Size z) : factor z ≤ 4 * K z^2 / z := by
  have hx := h.pos
  have he := pow_le_pow_left₀ h.hp.le h.high 2
  refine (div_le_div_of_nonneg_right he (pow_nonneg hx.le 3)).trans_eq ?_
  field_simp
  ring

theorem sensitivity_eq (z : ℝ) : sensitivity z = -(factor z * φ₂ z) := by
  unfold sensitivity factor φ₂
  ring

theorem Size.sensitivity_bound (h : Size z) : |sensitivity z| ≤ 8 := by
  have hx := h.pos
  have hk := h.kp
  rw [sensitivity_eq, abs_neg, abs_mul, abs_of_nonneg h.factor_nn]
  exact (mul_le_mul h.factor_bound h.φ₂_bound (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp; norm_num)

theorem scaled_eq (y : Profile) (z : ℝ) : scaled y z = (factor z : ℂ) * dz 1 y z := by
  unfold scaled factor
  push_cast
  ring

end ThinFilm.Modes
