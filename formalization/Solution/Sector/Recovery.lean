module

public import Solution.Sector.Limit

/-! Remove both resolvent factors. The loss is controlled by Cauchy's
estimate for a single derivative of each bounded exponential. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open Metric
variable {z : ℂ} {r : ℝ}

theorem remove_one (hr : 0 < r) (h : closedBall z r ⊆ Ω) (n : ℕ) :
    ‖approx n z * Rn n - approx n z‖ ≤ step n * (1/r) := by
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (approx_diff n).diffContOnCl (fun w hw => approx_contract (h (sphere_subset_closedBall hw)) n)
  have he : approx n z * Rn n - approx n z = (step n : ℂ) • deriv (approx n) z := by
    rw [Rn_eq,mul_sub,mul_one,mul_smul_comm,(approx_has n z).deriv,
      mul_neg (approx n z) (A n),smul_neg]
    abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (step_pos _)]
  exact mul_le_mul_of_nonneg_left hd (step_pos _).le

theorem remove_two (hr : 0 < r) (h : closedBall z r ⊆ Ω) (n : ℕ) :
    ‖approx n z * Rn n * Rn n - approx n z‖ ≤ step n * (1/r) + step n * (1/r) := by
  have h1 := remove_one hr h n
  apply (norm_sub_le_norm_sub_add_norm_sub _ (approx n z * Rn n) _).trans
  rw [← sub_mul]
  exact add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Rn_contract n)).trans h1)) h1

theorem approx_lim (hz : z ∈ Ω) :
    Tendsto (fun n => approx n z) atTop (𝓝 (E z)) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hz)
  apply (dd_lim hz).congr_dist
  have he := step_lim.mul_const (1/r)
  rw [zero_mul] at he
  have he' := he.add he
  rw [zero_add] at he'
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by
    rw [dist_eq_norm]; exact remove_two hr h n) he'

theorem contract (hz : z ∈ Ω) : ‖E z‖ ≤ 1 :=
  le_of_tendsto (approx_lim hz).norm (Eventually.of_forall (approx_contract hz))

theorem commute (hz : z ∈ Ω) : Commute inverseX (E z) :=
  tendsto_nhds_unique (((approx_lim hz).const_mul inverseX).congr'
    (Eventually.of_forall fun n => (approx_comm n z).eq)) ((approx_lim hz).mul_const inverseX)

theorem primitive (hz : z ∈ Ω) : -(E z * inverseX) = deriv F z := by
  have hrn : Tendsto (fun n => Rn n * inverseX) atTop (𝓝 inverseX) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [dist_eq_norm]; exact step_error i) step_lim)
  exact tendsto_nhds_unique ((approx_lim hz).mul hrn).neg (d_lim hz)

theorem has (hz : z ∈ Ω) : HasDerivAt E (deriv E z) z := (analytic z hz).differentiableAt.hasDerivAt

theorem evolution (hz : z ∈ Ω) : deriv E z * inverseX = -E z ∧ inverseX * deriv E z = -E z := by
  have he : HasDerivAt (fun w => -deriv F w) (-E z) z :=
    (F_analytic.deriv z hz).differentiableAt.hasDerivAt.neg
  constructor
  · apply ((has hz).mul_const inverseX).unique
    apply he.congr_of_eventuallyEq
    filter_upwards [opened.mem_nhds hz] with w hw
    rw [← primitive hw,neg_neg]
  · apply ((has hz).const_mul inverseX).unique
    apply he.congr_of_eventuallyEq
    filter_upwards [opened.mem_nhds hz] with w hw
    rw [(commute hw).eq,← primitive hw,neg_neg]

theorem addition {w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) (hs : z+w ∈ Ω) :
    E (z+w) = E z * E w :=
  tendsto_nhds_unique ((approx_lim hs).congr' (Eventually.of_forall fun n => approx_add n _ _))
    ((approx_lim hz).mul (approx_lim hw))

end ThinFilm.Sector
