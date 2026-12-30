module

public import Solution.Sector.Adjoint

/-! Cauchy estimates on proportional disks and the two form-norm bounds. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open Metric
variable {t : ℝ}

def cost := 1 / rad
theorem cost_pos : 0 < cost := one_div_pos.mpr rad_pos

theorem D_norm (ht : 0 < t) : ‖D t‖ ≤ cost/t := by
  have hd := analytic.differentiableOn.mono
    ((closure_ball_subset_closedBall (x := (t : ℂ)) (ε := rad*t)).trans (real_ball ht))
  rw [D,norm_neg,cost,← div_mul_eq_div_div]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (mul_pos rad_pos ht)
    hd.diffContOnCl (fun _ hz => contract (real_ball ht (sphere_subset_closedBall hz)))

theorem D_apply (ht : 0 < t) (x : X) : t * ‖D t x‖ ≤ cost * ‖x‖ := by
  rw [mul_comm t,← le_div_iff₀ ht,mul_div_right_comm]
  exact (D t).le_of_opNorm_le (D_norm ht) _

theorem v_est (ht : 0 < t) (x : X) {v : V} {Y Z : Op} (hy : ‖Y‖ ≤ 1) (hz : ‖Z‖ ≤ cost/t)
    (h : ‖v‖^2 ≤ (inner ℂ (Y x) (Z x)).re) : √t * ‖v‖ ≤ √cost * ‖x‖ := by
  have he := h.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Real.sq_sqrt ht.le,
    Real.sq_sqrt cost_pos.le]
  calc
    _ ≤ t * (1 * ‖x‖ * (cost/t * ‖x‖)) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul (Y.le_of_opNorm_le hy _) (Z.le_of_opNorm_le hz _)
        (norm_nonneg _) (by positivity))) ht.le
    _ = _ := by field_simp

theorem lift_norm (ht : 0 < t) (x : X) : √t * ‖lifted t x‖ ≤ √cost * ‖x‖ :=
  v_est ht x (S_norm _) (D_norm ht) (lift_coercive ht x)

theorem dual_norm (ht : 0 < t) (x : X) : √t * ‖dual t x‖ ≤ √cost * ‖x‖ :=
  v_est ht x (Y := (S t).adjoint) (Z := (D t).adjoint)
    (by rw [LinearIsometryEquiv.norm_map]; exact S_norm _)
    (by rw [LinearIsometryEquiv.norm_map]; exact D_norm ht)
    (dual_coercive ht x)

theorem smoothing : Smoothing S := by
  have hc := cost_pos
  refine ⟨⟨width⁻¹,E,inv_pos.mpr width_pos,by rw [sector_eq]; exact analytic,
    fun t ht => (S_eq ht).symm⟩,⟨rate,rate_pos,fun _ ht => decay ht⟩,
    cost+2*√cost,by positivity,?_⟩
  intro t ht x
  obtain ⟨hy,he,hB⟩ := lift_dom ht.1 x
  refine ⟨solve (D t x),profileV (dual t x),hy,profileV_in _,he,dual_eq ht.1 x,?_,?_⟩
  · rw [hB]
    exact (D_apply ht.1 x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · change √t * (‖second (profileV (lifted t x))‖ + ‖second (profileV (dual t x))‖) ≤ _
    rw [← (profileV_in _).norm,← (profileV_in (dual t x)).norm,inV_profileV,inV_profileV,mul_add]
    apply (add_le_add (lift_norm ht.1 x) (dual_norm ht.1 x)).trans
    linarith [mul_nonneg hc.le (norm_nonneg x)]

end ThinFilm.Sector
