module

public import Solution.Graph.Integrals

/-! At the dry edge only the first homogeneous mode could fail to decay.
The prescribed zero slope forces its integration constant to vanish. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes

variable {a b z : ℝ} {y : Profile}

theorem Zone.right (h : Zone b) : b ∈ Ioc 0 R := Ioo_subset_Ioc_self h.size.film

theorem delta₁ (hy : InD y) (h : Zone b) (ha : 0 < a) (hab : a < b) :
    ‖A₁ y b - A₁ y a‖ ≤ (18 * b / K b) * ‖B y‖ := by
  have hb := h.1
  have hk := h.size.kp
  rw [← variation₁ hy ha h.right.2 hab]
  exact term_norm_bound y ha h.right.2 μ₁_cts (by positivity) (h.i₁ ha hab)

theorem delta₂ (hy : InD y) (h : Zone b) (ha : 0 < a) (hab : a < b) :
    ‖A₂ y b - A₂ y a‖ ≤ (12 * K a ^ 2) * ‖B y‖ := by
  rw [← variation₂ hy ha h.right.2 hab]
  exact term_norm_bound y ha h.right.2 ψ_cts (by positivity) (h.i₂ ha hab)

theorem delta₃ (hy : InD y) (h : Zone b) (ha : 0 < a) (hab : a < b) :
    ‖A₃ y b - A₃ y a‖ ≤ (12 / (a * K a)) * ‖B y‖ := by
  have hk := (h.2 _ ⟨ha,hab.le⟩).kp
  rw [← variation₃ hy ha h.right.2 hab]
  exact term_norm_bound y ha h.right.2 μ₃_cts (by positivity) (h.i₃ ha hab)

def c₂ (h : Zone b) := ‖map₂ b h.right‖ + 12
def c₃ (h : Zone b) := ‖map₃ b h.right‖ + 12
def cost (h : Zone b) := 2*c₂ h + 3*c₃ h

theorem cost_pos (h : Zone b) : 0 < cost h := by unfold cost c₂ c₃; positivity

theorem A₂_bound (hy : InD y) (h : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖A₂ y z‖ ≤ c₂ h * K z ^ 2 * ‖B y‖ := by
  have ht := h.2 _ (Ioo_subset_Ioc_self hz)
  calc
    _ = ‖A₂ y b - (A₂ y b - A₂ y z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A₂ y b‖ + ‖A₂ y b - A₂ y z‖ := norm_sub_le ..
    _ ≤ (‖map₂ b h.right‖ * K z^2) * ‖B y‖ + 12 * K z^2 * ‖B y‖ := by
      refine add_le_add ?_ (delta₂ hy h hz.1 hz.2)
      rw [← eval₂ hy h.right]
      exact ((map₂ b h.right).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht.k1)) (norm_nonneg _))
    _ = _ := by rw [c₂]; ring

theorem A₃_bound (hy : InD y) (h : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖A₃ y z‖ ≤ c₃ h / (z * K z) * ‖B y‖ := by
  have ht := h.2 _ (Ioo_subset_Ioc_self hz)
  have hzk : z * K z ≤ 1 := by simpa only [pow_one] using ht.small_pow (show 1 ≤ 7 by decide)
  have hp := mul_pos hz.1 ht.kp
  calc
    _ = ‖A₃ y b - (A₃ y b - A₃ y z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A₃ y b‖ + ‖A₃ y b - A₃ y z‖ := norm_sub_le ..
    _ ≤ ‖map₃ b h.right‖ / (z * K z) * ‖B y‖ + 12 / (z * K z) * ‖B y‖ := by
      refine add_le_add ?_ (delta₃ hy h hz.1 hz.2)
      rw [← eval₃ hy h.right]
      exact ((map₃ b h.right).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right (norm_nonneg _) hzk)) (norm_nonneg _))
    _ = _ := by rw [c₃, add_div, add_mul]

theorem modes₂₃ (hy : InD y) (h : Zone b) (hz : z ∈ Ioo 0 b) :
    |φ₂ z| * ‖A₂ y z‖ + |φ₃ z| * ‖A₃ y z‖ ≤ cost h * z * ‖B y‖ := by
  have ht := h.2 _ (Ioo_subset_Ioc_self hz)
  have hk := ht.kp
  have hx := hz.1
  refine (add_le_add (mul_le_mul ht.φ₂_bound (A₂_bound hy h hz) (norm_nonneg _) (by positivity))
    (mul_le_mul ht.φ₃_bound (A₃_bound hy h hz) (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold cost
  field_simp

theorem A₁_control (hy : InD y) (h : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖A₁ y z‖ ≤ √z * ‖second y‖ + cost h * z * ‖B y‖ := by
  have ht := h.2 _ (Ioo_subset_Ioc_self hz)
  have hm := Ioo_subset_Ioc_self ht.film
  have he : (φ₁ z : ℂ) * A₁ y z = dz 1 y z -
      ((φ₂ z : ℂ) * A₂ y z + (φ₃ z : ℂ) * A₃ y z) := by
    rw [reconstruct y hm]
    ring
  calc
    _ ≤ ‖(φ₁ z : ℂ) * A₁ y z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (norm_nonneg _) (ht.slopeLow.trans (le_abs_self _))
    _ ≤ ‖dz 1 y z‖ + (‖(φ₂ z : ℂ) * A₂ y z‖ + ‖(φ₃ z : ℂ) * A₃ y z‖) := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le ..))
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (hy.1.slope_bound (Ioc_subset_Icc_self hm)) (modes₂₃ hy h hz)

theorem A₁_zero (hy : InD y) : Tendsto (A₁ y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb⟩ := eventually_zone.exists
  have ht : Tendsto (fun z => √z * ‖second y‖ + cost hb * z * ‖B y‖) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero] using
      (hz.sqrt.mul_const ‖second y‖).add ((hz.const_mul (cost hb)).mul_const ‖B y‖)
  apply squeeze_zero_norm' _ ht
  filter_upwards [Ioo_mem_nhdsGT hb.1] with z hz using A₁_control hy hb hz

theorem A₁_bound (hy : InD y) (h : Zone z) :
    ‖A₁ y z‖ ≤ (18 * z / K z) * ‖B y‖ := by
  have ht := ((A₁_zero hy).const_sub (A₁ y z)).norm
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT h.1] with a ha using delta₁ hy h ha.1 ha.2

end ThinFilm.Modes
