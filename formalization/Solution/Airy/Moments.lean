module

public import Solution.Airy.Equation

/-!
A bounded companion of the positive Airy solution, from a Laplace integral.
With ρ a nonreal cube root of unity, write
Mₙ(x) = ∫ (ρt)ⁿ exp(−t³/3 + ρxt) dt over t>0.
Differentiation in x shifts n by one. Integration in t gives M₂ = xM₀ + ρ²,
so the imaginary part of ρM₀ solves the homogeneous Airy equation.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def ρ : ℂ := ⟨-1/2, √3/2⟩

theorem rho_cube : ρ ^ 3 = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [ρ, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [congrArg (fun t => t * √3) h]

theorem norm_rho : ‖ρ‖ = 1 := by
  have h : ‖ρ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-1/2 : ℝ) * (-1/2) + √3/2 * (√3/2) = 1
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [norm_nonneg ρ]

def ray (x t : ℝ) : ℂ :=
  Complex.exp ((↑(-(1/3 : ℝ) * t ^ 3) : ℂ) + ↑x * (ρ * ↑t))

def argument (n : ℕ) (x t : ℝ) := (ρ * (t : ℂ)) ^ n * ray x t

def moment (n : ℕ) (x : ℝ) := ∫ t in Ioi (0:ℝ), argument n x t

def major (n : ℕ) (t : ℝ) := Real.exp 1 * (t ^ n * Real.exp (-(1/6) * t ^ 3))

private theorem major_int (n : ℕ) : IntegrableOn (major n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := ((3:ℕ) : ℝ))
    (b := 1/6) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by norm_num)
  unfold major
  simpa only [Real.rpow_natCast, IntegrableOn] using h.const_mul (Real.exp 1)

private theorem norm_ray (x t : ℝ) : ‖ray x t‖ = Real.exp (-(1/3) * t^3 - x*t/2) := by
  rw [ray, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  change Real.exp (_ + x * ((-1/2) * t - _ * 0)) = _
  congr 1
  ring

private theorem dominated (n : ℕ) {x t : ℝ} (hx : -1 < x) (ht : 0 ≤ t) :
    ‖argument n x t‖ ≤ major n t := by
  rw [argument, norm_mul, norm_pow, norm_mul, norm_rho, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht, norm_ray, major, mul_left_comm (Real.exp 1),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  rw [Real.exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith),
    mul_nonneg (show 0 ≤ x+1 by linarith) ht]

private theorem argument_cts (n : ℕ) (x : ℝ) : Continuous (argument n x) := by
  unfold argument ray
  fun_prop

theorem argument_int (n : ℕ) {x : ℝ} (hx : -1 < x) : IntegrableOn (argument n x) (Ioi 0) :=
  (major_int n).mono' (argument_cts n x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => dominated n hx (le_of_lt ht))

theorem moment_bound {x : ℝ} (hx : 0 ≤ x) :
    ‖moment 0 x‖ ≤ ∫ t in Ioi (0:ℝ), major 0 t :=
  norm_integral_le_of_norm_le (major_int 0) ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ ht => dominated 0 (by linarith : -1 < x) (le_of_lt ht))

private theorem deriv_x (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => argument n s t) (argument (n+1) x t) x := by
  have d := ((hasDerivAt_id' x).ofReal_comp.mul_const (ρ * (t:ℂ))).const_add
    ((↑(-(1/3 : ℝ) * t ^ 3) : ℂ))
  refine (d.cexp.const_mul ((ρ * (t:ℂ)) ^ n)).congr_deriv ?_
  simp only [argument, ray, Complex.ofReal_one, pow_succ]
  ring

theorem moment_deriv (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (moment n) (moment (n+1) x) x := by
  have h : -1 < x := by linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := argument n) (F' := argument (n+1)) (Ioi_mem_nhds h)
    (Eventually.of_forall fun y => (argument_cts n y).aestronglyMeasurable) (argument_int n h)
    (argument_cts (n+1) x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht _ hy =>
      dominated (n+1) hy (le_of_lt ht))
    (major_int (n+1)) (ae_of_all _ fun t y _ => deriv_x n y t)).2

private theorem ray_top {x : ℝ} (hx : 0 ≤ x) : Tendsto (ray x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop
        (by norm_num : (0:ℝ) < 1/3))) (.of_forall fun t => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply, norm_ray, Real.exp_le_exp]
  nlinarith [mul_nonneg hx ht]

private theorem deriv_t (x t : ℝ) :
    HasDerivAt (fun s => ρ^2 * ray x s)
      ((x : ℂ) * argument 0 x t - argument 2 x t) t := by
  have d := (((hasDerivAt_pow 3 t).const_mul (-(1/3 : ℝ))).ofReal_comp).add
    (((hasDerivAt_id' t).ofReal_comp.const_mul ρ).const_mul (x:ℂ))
  refine (d.cexp.const_mul (ρ^2)).congr_deriv ?_
  simp only [Pi.add_apply, argument]
  change ρ ^ 2 * (ray x t * ((↑(-(1/3 : ℝ) * ((↑(3:ℕ) : ℝ) * t ^ (3-1:ℕ))) : ℂ) +
    (x:ℂ) * (ρ * ↑(1:ℝ)))) = _
  push_cast
  linear_combination (x : ℂ) * ray x t * rho_cube

theorem moment_two {x : ℝ} (hx : 0 ≤ x) :
    moment 2 x = x * moment 0 x + ρ ^ 2 := by
  have hx' : -1 < x := by linarith
  have hi := argument_int 0 hx'
  have hj := argument_int 2 hx'
  have ht : Tendsto (fun t => ρ ^ 2 * ray x t) atTop (𝓝 0) := by
    simpa using (ray_top hx).const_mul (ρ ^ 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f' := fun t => (x:ℂ) * argument 0 x t - argument 2 x t)
    (fun t _ => deriv_t x t) ((hi.const_mul (x:ℂ)).sub hj) ht
  rw [integral_sub (hi.const_mul (x:ℂ)) hj, integral_const_mul,
    show ray x 0 = 1 by simp [ray], mul_one, zero_sub] at h
  unfold moment
  linear_combination -h

end ThinFilm.Airy
