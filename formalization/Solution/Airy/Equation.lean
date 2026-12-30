module

public import Solution.Airy.Series

/-! The normalization and Wronskian use Euler's reflection formula. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def a₀ : ℝ := 1 / (3 ^ (2/3 : ℝ) * Real.Gamma (2/3))
def a₁ : ℝ := 1 / (3 ^ (1/3 : ℝ) * Real.Gamma (1/3))

theorem gamma₁ : 0 < Real.Gamma (1/3) := Real.Gamma_pos_of_pos (by norm_num)
theorem gamma₂ : 0 < Real.Gamma (2/3) := Real.Gamma_pos_of_pos (by norm_num)

theorem a₀_pos : 0 < a₀ := by
  have := gamma₂
  unfold a₀
  positivity

theorem a₁_pos : 0 < a₁ := by
  have := gamma₁
  unfold a₁
  positivity

def lin (c d : ℝ) (x : ℝ) := c * series 0 x + d * series 1 x

theorem ai_eq : Ai = lin a₀ (-a₁) := by
  ext x
  unfold Ai lin a₀ a₁ series
  ring

theorem bi_eq : Bi = lin (√3 * a₀) (√3 * a₁) := by
  have h₀ : √3 / 3 ^ (2/3 : ℝ) = (3 ^ (1/6 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by norm_num : (0:ℝ) < 3),
      show (1:ℝ)/2 - 2/3 = -(1/6) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  have h₁ : √3 / 3 ^ (1/3 : ℝ) = 3 ^ (1/6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by norm_num : (0:ℝ) < 3),
      show (1:ℝ)/2 - 1/3 = 1/6 by norm_num]
  ext x
  change series 0 x / (3 ^ (1/6 : ℝ) * Real.Gamma (2/3)) +
    series 1 x * 3 ^ (1/6 : ℝ) / Real.Gamma (1/3) = _
  unfold lin a₀ a₁
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
    ← div_div (√3) (3 ^ (2/3 : ℝ)), ← div_div (√3) (3 ^ (1/3 : ℝ)), h₀, h₁]
  ring

theorem lin_smooth (c d : ℝ) : ContDiff ℝ ∞ (lin c d) :=
  (contDiff_const.mul (series_smooth (j := 0) (by decide))).add
    (contDiff_const.mul (series_smooth (j := 1) (by decide)))

theorem lin_deriv (c d : ℝ) (x : ℝ) :
    HasDerivAt (lin c d) (c * deriv (series 0) x + d * deriv (series 1) x) x :=
  (((series_smooth (j := 0) (by decide)).differentiable (by simp) x).hasDerivAt.const_mul c).add
    (((series_smooth (j := 1) (by decide)).differentiable (by simp) x).hasDerivAt.const_mul d)

theorem lin_second (c d : ℝ) (x : ℝ) :
    HasDerivAt (deriv (lin c d)) (x * lin c d x) x := by
  rw [show deriv (lin c d) = fun t => c * deriv (series 0) t + d * deriv (series 1) t from
    funext fun t => (lin_deriv c d t).deriv]
  refine (((series_second (j := 0) (by decide) x).const_mul c).add
    ((series_second (j := 1) (by decide) x).const_mul d)).congr_deriv ?_
  unfold lin
  ring

theorem lin_zero (c d : ℝ) : lin c d 0 = c := by simp [lin, series_zero]

theorem lin_deriv_zero (c d : ℝ) : deriv (lin c d) 0 = d := by
  simp [(lin_deriv c d 0).deriv, deriv_series_zero (j := 0) (by decide),
    deriv_series_zero (j := 1) (by decide)]

theorem ai_zero : Ai 0 = a₀ := by rw [ai_eq, lin_zero]
theorem ai_deriv_zero : deriv Ai 0 = -a₁ := by rw [ai_eq, lin_deriv_zero]
theorem bi_zero : Bi 0 = √3 * a₀ := by rw [bi_eq, lin_zero]
theorem bi_deriv_zero : deriv Bi 0 = √3 * a₁ := by rw [bi_eq, lin_deriv_zero]

theorem ai_smooth : ContDiff ℝ ∞ Ai := ai_eq.symm ▸ lin_smooth _ _
theorem bi_smooth : ContDiff ℝ ∞ Bi := bi_eq.symm ▸ lin_smooth _ _

theorem ai_deriv (x : ℝ) : HasDerivAt Ai (deriv Ai x) x :=
  (ai_smooth.differentiable (by simp) x).hasDerivAt
theorem bi_deriv (x : ℝ) : HasDerivAt Bi (deriv Bi x) x :=
  (bi_smooth.differentiable (by simp) x).hasDerivAt
theorem ai_second (x : ℝ) : HasDerivAt (deriv Ai) (x * Ai x) x := by rw [ai_eq]; apply lin_second
theorem bi_second (x : ℝ) : HasDerivAt (deriv Bi) (x * Bi x) x := by rw [bi_eq]; apply lin_second

theorem both_solutions :
    ∀ f ∈ ({Ai, Bi} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧
      ∀ x, iteratedDeriv 2 f x = x * f x := by
  simp only [mem_insert_iff, mem_singleton_iff, iteratedDeriv_succ, iteratedDeriv_zero]
  rintro f (rfl | rfl)
  · exact ⟨ai_smooth, fun x => (ai_second x).deriv⟩
  · exact ⟨bi_smooth, fun x => (bi_second x).deriv⟩

theorem bi_bound {x : ℝ} (hx : 0 ≤ x) : √3 * a₀ + √3 * a₁ * x ≤ Bi x := by
  rw [bi_eq, lin]
  have h0 := a₀_pos
  have h1 := a₁_pos
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (by simpa using series_lower 0 hx)) (mul_le_mul_of_nonneg_left
      (by simpa using series_lower 1 hx) (by positivity))

theorem bi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Bi x := by
  have h0 := a₀_pos
  have h1 := a₁_pos
  exact lt_of_lt_of_le (by positivity) (bi_bound hx)

theorem bi_top : Tendsto Bi atTop atTop := by
  have h0 := a₀_pos
  have h1 := a₁_pos
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop
    (show 0 < √3 * a₁ by positivity))
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact le_trans (le_add_of_nonneg_left (by positivity)) (bi_bound hx)

theorem bi_deriv_pos {x : ℝ} (hx : 0 ≤ x) : 0 < deriv Bi x := by
  have hm : MonotoneOn (deriv Bi) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr (fun y => (bi_second y).continuousAt)).continuousOn
      (fun y _ => (bi_second y).differentiableAt.differentiableWithinAt)
    intro y hy
    have h : 0 ≤ y := interior_subset hy
    rw [(bi_second y).deriv]
    exact mul_nonneg h (bi_pos h).le
  apply lt_of_lt_of_le _ (hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx)
  rw [bi_deriv_zero]
  exact mul_pos (by positivity) a₁_pos

/-- For two solutions of the same equation the Wronskian is constant. -/
theorem wronskian_const (u v : ℝ → ℝ)
    (du : ∀ x, HasDerivAt u (deriv u x) x) (dv : ∀ x, HasDerivAt v (deriv v x) x)
    (ddu : ∀ x, HasDerivAt (deriv u) (x * u x) x)
    (ddv : ∀ x, HasDerivAt (deriv v) (x * v x) x) (x : ℝ) :
    u x * deriv v x - deriv u x * v x = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  have h (y : ℝ) : HasDerivAt (fun z => u z * deriv v z - deriv u z * v z) 0 y :=
    (((du y).mul (ddv y)).sub ((ddu y).mul (dv y))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0

theorem gamma_product : Real.Gamma (1/3) * Real.Gamma (2/3) = π / (√3 / 2) := by
  simpa only [show (1:ℝ)-1/3 = 2/3 by ring, show π*(1/3) = π/3 by ring,
    Real.sin_pi_div_three] using Real.Gamma_mul_Gamma_one_sub (1/3)

theorem wronskian (x : ℝ) : Ai x * deriv Bi x - deriv Ai x * Bi x = 1 / π := by
  rw [wronskian_const Ai Bi ai_deriv bi_deriv ai_second bi_second x, ai_zero, bi_deriv_zero,
    ai_deriv_zero, bi_zero]
  have hexp : (3 : ℝ) ^ (1/3 : ℝ) * 3 ^ (2/3 : ℝ) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3), show (1:ℝ)/3+2/3 = 1 by ring, Real.rpow_one]
  calc
    _ = 2 * √3 * (a₁ * a₀) := by ring
    _ = 1 / π := by
      rw [a₁, a₀, one_div_mul_one_div, mul_mul_mul_comm, hexp, gamma_product]
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      have hp := Real.pi_pos
      field_simp
      nlinarith

end ThinFilm.Airy
