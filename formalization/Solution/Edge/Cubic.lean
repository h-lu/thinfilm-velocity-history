module

public import Solution.Edge.Limit

/-! The cubic quotient differs from the linear expression by a remainder
that tends uniformly to zero, also for the time increments. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

def cubic (z : ℝ) (x : ℂ) := ((wave z+x)^3-wave z^3)/(3*(z:ℂ)^3)
def remainder (z : ℝ) (x : ℂ) := (wave z*x^2 + x^3/3)/(z:ℂ)^3

theorem expand (z : ℝ) (f : Profile) :
    cubic z (dz 1 f z) = scaled f z + remainder z (dz 1 f z) := by
  unfold cubic scaled remainder wave
  ring

def remCost (C z : ℝ) := 4*C^2*(K z)⁻¹^3 + 4*C^3/3*(K z)⁻¹^6

theorem rem_limit (C : ℝ) : Tendsto (remCost C) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp K_top
  simpa only [remCost,Function.comp_def,zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 6 ≠ 0),
    mul_zero,add_zero] using! ((h.pow 3).const_mul (4*C^2)).add ((h.pow 6).const_mul (4*C^3/3))

theorem remainder_bound {x y : ℂ} {d z C : ℝ} (hz : Size z)
    (h : Bound d (C*z/K z^2) x y) :
    Bound d (remCost C z) (remainder z x) (remainder z y) := by
  apply (((h.sq.scale (wave z)).add (h.cube.divide 3)).divide ((z:ℂ)^3)).mono
  have hx := hz.pos
  have hk := hz.kp
  rw [wave,norm_pow,Complex.norm_of_nonneg hx.le,Complex.norm_of_nonneg hz.hp.le,
    show ‖(3:ℂ)‖ = 3 by norm_num]
  apply (div_le_div_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right hz.high (by positivity : 0 ≤ 2*(C*z/K z^2)^2)) _) (by positivity :
      0 ≤ z^3)).trans_eq
  unfold remCost
  field_simp
  ring

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z b : ℝ}

def errorCost (p : Setting) (hb : Zone b) (z : ℝ) :=
  modulus hb z * cost p hb + remCost (heightCost p hb) z

theorem error_limit (p : Setting) (hb : Zone b) :
    Tendsto (errorCost p hb) (𝓝[>] 0) (𝓝 0) := by
  have he := ((modulus_limit hb).mul_const (cost p hb)).add (rem_limit (heightCost p hb))
  rwa [zero_mul,add_zero] at he

def error (hp : p.Valid) (b : ℝ) (y : Param hp) (z t : ℝ) :=
  cubic z (r hp y t z) - theta hp b y t

theorem Step.error_diff (h : Step hp u y s t d) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖error hp b y z s-error hp b y z t‖ ≤ errorCost p hb z*d := by
  have hr := remainder_bound (hb.2 _ (Ioo_subset_Ioc_self hz)) (h.best_scale hb hz)
  have he (a : ℝ) : error hp b y z a = (scaled (W hp y a) z - theta hp b y a) +
      remainder z (r hp y a z) := by
    rw [error,r,expand]
    abel
  rw [he,he,add_sub_add_comm,errorCost,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h.linear_rate hb hz) hr.diff)

theorem error_value (h : Ready hp u y) (hb : Zone b) (ht : Still p u t) (hz : z ∈ Ioo 0 b) :
    ‖error hp b y z t‖ ≤ errorCost p hb z := by
  have he : error hp b y z 0 = 0 := by
    rw [error,r_zero hp y ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,theta_zero h hb]
    simp [cubic]
  have hd := (Step.initial h ht).error_diff hb hz
  rwa [he,sub_zero,mul_one] at hd

end ThinFilm.Edge
