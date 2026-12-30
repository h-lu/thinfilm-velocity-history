module

public import Solution.Definitions

/-!
Construction of the two real solutions of the Airy equation from the series in
the audited definitions. Shift the summation index before differentiation.
The second derivative of term n+1 is exactly x times term n.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

private def den (j n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ((3 * (k : ℝ) + j + 3) * (3 * (k : ℝ) + j + 2))

private theorem den_succ (j n : ℕ) :
    den j (n+1) = den j n * ((3 * (n : ℝ) + j + 3) * (3 * (n : ℝ) + j + 2)) :=
  Finset.prod_range_succ _ _

private theorem den_lower (j n : ℕ) : (n.factorial : ℝ) ≤ den j n := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, den_succ, mul_comm]
    exact mul_le_mul ih (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n])
      (by positivity) ((by positivity : 0 ≤ (n.factorial : ℝ)).trans ih)

private theorem den_pos (j n : ℕ) : 0 < den j n :=
  lt_of_lt_of_le (by positivity) (den_lower j n)

theorem term_summable (j : ℕ) (x : ℝ) : Summable (airyTerm j x) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|x| ^ 3)).mul_left (|x| ^ j))
  intro n
  change ‖x ^ (3*n+j) / den j n‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (den_pos j n), pow_add, pow_mul,
    mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (den_lower j n)) (by positivity)

def series (j : ℕ) (x : ℝ) : ℝ := ∑' n, airyTerm j x n

theorem term_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ airyTerm j x n :=
  div_nonneg (pow_nonneg hx _) (den_pos j n).le

theorem series_lower (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ j ≤ series j x := by
  simpa [series, airyTerm] using (term_summable j x).le_tsum 0 (fun n _ => term_nonneg j hx n)

private def dTail (j n : ℕ) (x : ℝ) :=
  x ^ (3*n+j+2) / (den j n * (3 * (n : ℝ) + j + 2))

private theorem tail_deriv (j n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => airyTerm j y (n+1)) (dTail j n x) x := by
  change HasDerivAt (fun y => y ^ (3*(n+1)+j) / den j (n+1)) _ _
  refine ((hasDerivAt_pow _ x).div_const _).congr_deriv ?_
  unfold dTail
  rw [den_succ, show 3*(n+1)+j-1 = 3*n+j+2 by omega]
  push_cast
  have hd := den_pos j n
  field_simp
  ring

private theorem dTail_deriv (j n : ℕ) (x : ℝ) :
    HasDerivAt (dTail j n) (x * airyTerm j x n) x := by
  unfold dTail
  refine ((hasDerivAt_pow _ x).div_const _).congr_deriv ?_
  change _ = x * (x ^ (3*n+j) / den j n)
  rw [show 3*n+j+2-1 = 3*n+j+1 by omega, pow_succ]
  push_cast
  have hd := den_pos j n
  field_simp

private theorem dTail_bound (j n : ℕ) {y r : ℝ} (hy : |y| ≤ r) :
    ‖dTail j n y‖ ≤ r ^ 2 * airyTerm j r n := by
  have hr := (abs_nonneg y).trans hy
  have hd := den_pos j n
  unfold dTail
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < den j n *
    (3 * (n : ℝ) + j + 2))]
  change _ ≤ r ^ 2 * (r ^ (3*n+j) / den j n)
  rw [← mul_div_assoc, mul_comm (r ^ 2), ← pow_add]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg y) hy _) hd
    (le_mul_of_one_le_right hd.le (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]))

private theorem ddTail_bound (j n : ℕ) {y r : ℝ} (hy : |y| ≤ r) :
    ‖y * airyTerm j y n‖ ≤ r * airyTerm j r n := by
  change ‖y * (y ^ (3*n+j) / den j n)‖ ≤ r * (r ^ (3*n+j) / den j n)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos (den_pos j n)]
  exact mul_le_mul hy (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy _)
    (den_pos j n).le) (div_nonneg (pow_nonneg (abs_nonneg y) _) (den_pos j n).le) ((abs_nonneg y).trans hy)

private theorem series_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (series j) ((j : ℝ) * x ^ (j - 1) + ∑' n, dTail j n x) x := by
  have split : series j = fun y => y^j + ∑' n, airyTerm j y (n+1) := by
    funext y
    rw [series, (term_summable j y).tsum_eq_zero_add]
    simp [airyTerm]
  rw [split]
  let r := |x| + 1
  have hx : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  refine (hasDerivAt_pow j x).add (hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => airyTerm j y (n+1)) (g' := dTail j)
    ((term_summable j r).mul_left (r^2)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => tail_deriv j n y) (fun n y hy => dTail_bound j n (abs_lt.mpr hy).le)
    hx ?_ hx)
  exact (summable_nat_add_iff 1).mpr (term_summable j x)

theorem series_second {j : ℕ} (hj : j ≤ 1) (x : ℝ) :
    HasDerivAt (deriv (series j)) (x * series j x) x := by
  have he : deriv (series j) = fun y => (j : ℝ) + ∑' n, dTail j n y := by
    funext y
    rw [(series_deriv j y).deriv, Nat.sub_eq_zero_of_le hj, pow_zero, mul_one]
  let r := |x| + 1
  have hx : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  rw [he, series, ← tsum_mul_left]
  refine HasDerivAt.const_add _ (hasDerivAt_tsum_of_isPreconnected
    (g := dTail j) (g' := fun n y => y * airyTerm j y n)
    ((term_summable j r).mul_left r) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => dTail_deriv j n y) (fun n y hy => ddTail_bound j n (abs_lt.mpr hy).le)
    hx ?_ hx)
  exact Summable.of_norm_bounded ((term_summable j |x|).mul_left (|x|^2))
    (fun n => dTail_bound j n le_rfl)

theorem series_smooth {j : ℕ} (hj : j ≤ 1) : ContDiff ℝ ∞ (series j) := by
  have df : Differentiable ℝ (series j) := fun x => (series_deriv j x).differentiableAt
  have dg : Differentiable ℝ (deriv (series j)) := fun x =>
    (series_second hj x).differentiableAt
  have he : deriv (deriv (series j)) = fun x => x * series j x :=
    funext fun x => (series_second hj x).deriv
  suffices ∀ n : ℕ, ContDiff ℝ n (series j) ∧ ContDiff ℝ n (deriv (series j)) from
    contDiff_infty.mpr fun n => (this n).1
  intro n
  induction n with
  | zero => simp only [Nat.cast_zero, contDiff_zero]; exact ⟨df.continuous, dg.continuous⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv, he]
    exact ⟨⟨df, by simp, ih.2⟩, dg, by simp, contDiff_id.mul ih.1⟩

theorem series_zero (j : ℕ) : series j 0 = (0 : ℝ)^j := by
  rw [series, (term_summable j 0).tsum_eq_zero_add]
  have ht (n : ℕ) : airyTerm j 0 (n+1) = 0 := by
    simp only [airyTerm, zero_pow (show 3*(n+1)+j ≠ 0 by omega), zero_div]
  simp [ht, show airyTerm j 0 0 = (0 : ℝ)^j by simp [airyTerm]]

theorem deriv_series_zero {j : ℕ} (hj : j ≤ 1) : deriv (series j) 0 = j := by
  have ht (n : ℕ) : dTail j n 0 = 0 := by
    simp only [dTail, zero_pow (show 3*n+j+2 ≠ 0 by omega), zero_div]
  simp [(series_deriv j 0).deriv, Nat.sub_eq_zero_of_le hj, ht]

end ThinFilm.Airy
