module

public import Solution.Airy.Moments

/-! Identification of the bounded solution. The initial moments are Gamma
integrals. A Wronskian calculation identifies their imaginary part with Ai. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def initialMoment (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (((n:ℝ)+1)/3) * (1/3) * Real.Gamma (((n:ℝ)+1)/3)

theorem moment_zero (n : ℕ) : moment n 0 = ρ ^ n * (initialMoment n : ℂ) := by
  have h : ∫ t in Ioi (0:ℝ), t ^ n * Real.exp (-(1/3) * t ^ 3) = initialMoment n := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (q := (n : ℝ)) (p := 3) (b := 1/3)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    have he : (1/3 : ℝ) ^ (-((n:ℝ)+1) / 3) = (3:ℝ)^(((n:ℝ)+1)/3) := by
      rw [neg_div, one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), inv_inv]
    rw [he] at h
    simpa only [Real.rpow_natCast, Real.rpow_ofNat, initialMoment] using h
  rw [moment, ← h, ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [argument, ray, Complex.ofReal_zero, zero_mul, add_zero, mul_pow, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_exp, mul_assoc]

def companion (x : ℝ) := (ρ * moment 0 x).im
def slope (x : ℝ) := (ρ * moment 1 x).im

theorem companion_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt companion (slope x) x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((moment_deriv 0 hx).const_mul ρ)

theorem slope_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt slope (x * companion x) x := by
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    ((moment_deriv 1 hx).const_mul ρ)).congr_deriv ?_
  change (ρ * moment 2 x).im = x * (ρ * moment 0 x).im
  rw [moment_two hx, mul_add, mul_left_comm ρ (x : ℂ), ← pow_succ', rho_cube,
    Complex.add_im, Complex.one_im, add_zero, Complex.im_ofReal_mul]

theorem companion_zero : companion 0 = √3/2 * initialMoment 0 := by
  rw [companion, moment_zero, pow_zero, one_mul, Complex.im_mul_ofReal]
  rfl

theorem slope_zero : slope 0 = -(√3/2) * initialMoment 1 := by
  rw [slope, moment_zero, pow_one, ← mul_assoc, Complex.im_mul_ofReal, Complex.mul_im]
  change ((-1/2) * (√3 / 2) + (√3 / 2) * (-1 / 2)) * _ = _
  ring

theorem companion_pos : 0 < companion 0 := by
  rw [companion_zero, initialMoment, Nat.cast_zero, zero_add]
  have := gamma₁
  positivity

theorem matching_slope : companion 0 * a₁ + slope 0 * a₀ = 0 := by
  rw [companion_zero, slope_zero, initialMoment, initialMoment, Nat.cast_zero, Nat.cast_one,
    zero_add, show (1:ℝ)+1 = 2 by norm_num, a₀, a₁]
  have h1 := gamma₁
  have h2 := gamma₂
  field_simp
  ring

private theorem const_on_pos {f : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivAt f 0 t)
    {x : ℝ} (hx : 0 ≤ x) : f x = f 0 := by
  have hc : ContinuousOn f (Ici 0) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hp := monotoneOn_of_deriv_nonneg (convex_Ici _) hc hd
    (fun y hy => (h y (interior_subset hy)).deriv.ge)
  have hn := antitoneOn_of_deriv_nonpos (convex_Ici _) hc hd
    (fun y hy => (h y (interior_subset hy)).deriv.le)
  exact (hn le_rfl hx hx).antisymm (hp le_rfl hx hx)

private theorem companion_wr (f : ℝ → ℝ) (df : ∀ t, HasDerivAt f (deriv f t) t)
    (ddf : ∀ t, HasDerivAt (deriv f) (t * f t) t) {x : ℝ} (hx : 0 ≤ x) :
    companion x * deriv f x - slope x * f x = companion 0 * deriv f 0 - slope 0 * f 0 := by
  apply const_on_pos (f := fun y => companion y * deriv f y - slope y * f y) _ hx
  intro t ht
  exact (((companion_deriv ht).mul (ddf t)).sub
    ((slope_deriv ht).mul (df t))).congr_deriv (by ring)

theorem identify {x : ℝ} (hx : 0 ≤ x) : companion 0 * Ai x = a₀ * companion x := by
  let f := fun t => (companion 0 * Ai t - a₀ * companion t) / Bi t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f 0 t := by
    have h := companion_wr Bi bi_deriv bi_second ht
    have h0 := wronskian_const Ai Bi ai_deriv bi_deriv ai_second bi_second t
    rw [ai_zero, ai_deriv_zero] at h0
    refine ((((ai_deriv t).const_mul (companion 0)).sub
      ((companion_deriv ht).const_mul a₀)).div (bi_deriv t) (bi_pos ht).ne').congr_deriv ?_
    apply div_eq_zero_iff.mpr
    left
    simp only [Pi.sub_apply]
    linear_combination -companion 0 * h0 + a₀ * h - Bi 0 * matching_slope
  have hf := const_on_pos hd hx
  have hf0 : f 0 = 0 := by simp [f, ai_zero, mul_comm]
  have h := (hf.trans hf0)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (bi_pos hx).ne')

theorem ai_bounded : ∃ C : ℝ, ∀ x ≥ 0, |Ai x| ≤ C := by
  refine ⟨a₀ * (∫ t in Ioi (0:ℝ), major 0 t) / companion 0, fun x hx => ?_⟩
  rw [le_div_iff₀ companion_pos, mul_comm, ← abs_of_pos companion_pos, ← abs_mul,
    identify hx, abs_mul, abs_of_pos a₀_pos]
  refine mul_le_mul_of_nonneg_left ?_ a₀_pos.le
  apply le_trans (Complex.abs_im_le_norm (ρ * moment 0 x))
  rw [norm_mul, norm_rho, one_mul]
  exact moment_bound hx

theorem coord_zero : Tendsto airyZ atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ai_bounded
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := π*C) |>.div_atTop bi_top)
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.norm_eq_abs, airyZ, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (bi_pos hx)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x hx) Real.pi_pos.le)
    (bi_pos hx).le

end ThinFilm.Airy
