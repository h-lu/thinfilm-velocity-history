module

public import Solution.Graph.Frame

/-! A common neighborhood for the pointwise estimates in §§2–5. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

theorem K_anti {x z : ℝ} (hx : 0 < x) (hz : z < 1) (h : x ≤ z) : K z ≤ K x := by
  have hz' := hx.trans_le h
  apply Real.rpow_le_rpow (log_pos ⟨hz',hz⟩).le _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx h))
    (by norm_num)

theorem K_cont {s : Set ℝ} (hs : s ⊆ Ioo 0 1) : ContinuousOn K s :=
  fun _ hx => (K_deriv (hs hx)).continuousAt.continuousWithinAt

theorem small_log (n : ℕ) :
    Tendsto (fun z => z * K z ^ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).const_mul (3^n)
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz
    exact mul_nonneg hz.1.le (pow_nonneg (K_pos hz).le n)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    K_top.eventually (eventually_ge_atTop 1)] with z hz hK
  change z * K z ^ n ≤ 3 ^ n * (Real.log z⁻¹ ^ n * Real.exp (-Real.log z⁻¹))
  rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hz.1), inv_inv, ← mul_assoc, ← mul_pow,
    ← one_div z, ← K_cube hz, ← pow_mul, mul_comm _ z]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) hz.1.le

theorem small_sqrt_log (n : ℕ) :
    Tendsto (fun z => √z * K z ^ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (small_log (n * 2)).sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz
  rw [Real.sqrt_mul hz.1.le, pow_mul, Real.sqrt_sq (pow_nonneg (K_pos hz).le n)]

namespace Modes

structure Size (z : ℝ) : Prop where
  film : z ∈ Ioo 0 R
  unit : z ∈ Ioo 0 1
  large : 4 ≤ K z
  small : z * K z ^ 7 ≤ 1
  sqrt : √z * K z ^ 3 ≤ 1
  low : z * K z ≤ 2 * H z
  high : H z ≤ 2 * z * K z
  slopeLow : 1 ≤ dz 1 H z
  slopeHigh : dz 1 H z ≤ 2 * K z
  curveHigh : |dz 2 H z| * z * K z ^ 2 ≤ 2
  defect : |φ₂ z| * K z ^ 2 ≤ 2 * z

def Zone (z₀ : ℝ) := 0 < z₀ ∧ ∀ z ∈ Ioc 0 z₀, Size z

theorem eventually_size : ∀ᶠ z in 𝓝[>] (0:ℝ), Size z := by
  have hc := curvature_equiv.abs
  have hd := defect_equiv.abs
  rw [abs_one] at hc hd
  filter_upwards [Ioo_mem_nhdsGT length_pos, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    K_top.eventually (eventually_ge_atTop 4), (small_log 7).eventually_le_const zero_lt_one,
    (small_sqrt_log 3).eventually_le_const zero_lt_one,
    height_equiv.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
    height_equiv.eventually_le_const (show (1:ℝ) < 2 by norm_num),
    slope_equiv.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
    slope_equiv.eventually_le_const (show (1:ℝ) < 2 by norm_num),
    hc.eventually_le_const (show (1:ℝ) < 2 by norm_num),
    hd.eventually_le_const (show (1:ℝ) < 2 by norm_num)]
    with z hz hz' hK hs hsq hl hu hsl hsu hcu hde
  have hk := K_pos hz'
  have hzk := mul_pos hz.1 hk
  refine ⟨hz,hz',hK,hs,hsq,?_,?_,?_,(div_le_iff₀ hk).mp hsu,?_,?_⟩
  · linarith [(le_div_iff₀ hzk).mp hl]
  · linarith [(div_le_iff₀ hzk).mp hu]
  · linarith [(le_div_iff₀ hk).mp hsl]
  · simpa only [abs_mul, abs_neg, abs_of_pos hz.1, abs_of_nonneg (sq_nonneg (K z))] using hcu
  · apply (div_le_iff₀ hz.1).mp
    simpa only [abs_div, abs_mul, abs_of_pos hz.1, abs_of_nonneg (sq_nonneg (K z)), φ₂,
      abs_sub_comm (H z) (z * dz 1 H z)] using hde

theorem eventually_zone : ∀ᶠ z in 𝓝[>] (0:ℝ), Zone z := by
  obtain ⟨b,hb,h⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp eventually_size
  filter_upwards [Ioo_mem_nhdsGT hb] with z hz
  exact ⟨hz.1, fun x hx => h ⟨hx.1,hx.2.trans_lt hz.2⟩⟩

variable {x z b : ℝ}

theorem Zone.size (h : Zone b) : Size b := h.2 b (right_mem_Ioc.mpr h.1)

theorem Zone.mono (h : Zone b) (hz : z ∈ Ioc 0 b) : Zone z :=
  ⟨hz.1, fun _ hx => h.2 _ ⟨hx.1,hx.2.trans hz.2⟩⟩

namespace Size

theorem pos (h : Size z) : 0 < z := h.film.1
theorem kp (h : Size z) : 0 < K z := K_pos h.unit
theorem hp (h : Size z) : 0 < H z := wave_pos h.film
theorem k1 (h : Size z) : 1 ≤ K z := by linarith [h.large]
theorem k3 (h : Size z) : 64 ≤ K z ^ 3 :=
  le_trans (by norm_num : (64:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) h.large 3)

theorem small_pow (h : Size z) {n : ℕ} (hn : n ≤ 7) : z * K z ^ n ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.k1 hn) h.pos.le).trans h.small

theorem lower_cube (h : Size z) : z ^ 3 * K z ^ 3 ≤ 8 * H z ^ 3 := by
  simpa only [mul_pow, show (2:ℝ)^3 = 8 by norm_num] using
    pow_le_pow_left₀ (mul_nonneg h.pos.le h.kp.le) h.low 3

end Size
end ThinFilm.Modes
