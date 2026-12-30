module

public import Solution.Airy.Curvature

/-! The cancellation in H−zH′ and the size of the intercept. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

theorem log_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < 3 * Real.log (1/z) :=
  mul_pos (by norm_num) (Real.log_pos (by rw [lt_div_iff₀ hz.1, one_mul]; exact hz.2))

theorem K_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < K z :=
  Real.rpow_pos_of_pos (log_pos hz) _

theorem K_cube {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : K z ^ 3 = 3 * Real.log (1/z) := by
  rw [K, show (1:ℝ)/3 = (↑(3:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (log_pos hz).le (by decide)

theorem K_top : Tendsto K (𝓝[>] (0:ℝ)) atTop := by
  have h := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  unfold K
  simpa only [one_div, Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (h.const_mul_atTop (by norm_num : (0:ℝ) < 3))

theorem K_deriv {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K (-1 / (z * K z ^ 2)) z := by
  let u := fun x : ℝ => 3 * Real.log (1/x)
  have he : u = fun x => 3 * -Real.log x := by ext; simp [u]
  have du : HasDerivAt u (3 * -(1/z)) z := by
    rw [he]
    exact (((hasDerivAt_id' z).log hz.1.ne').neg.const_mul 3)
  have h : 0 < u z := log_pos hz
  refine (du.rpow_const (p := 1/3) (Or.inl h.ne')).congr_deriv ?_
  change _ = -1 / (z * (u z ^ (1/3:ℝ)) ^ 2)
  rw [← Real.rpow_mul_natCast h.le, show (1:ℝ)/3-1 = -(1/3 * ↑(2:ℕ)) by norm_num,
    Real.rpow_neg h.le]
  ring

theorem H_deriv {z : ℝ} (hz : z ∈ Ioo 0 R) : HasDerivAt H (dz 1 H z) z := by
  have hd := (smooth.contDiffAt (Ioc_mem_nhds hz.1 hz.2)).differentiableAt (by simp)
  simpa only [dz, iteratedDerivWithin_succ, iteratedDerivWithin_zero, derivWithin_of_mem_nhds
    (Icc_mem_nhds hz.1 hz.2)] using hd.hasDerivAt

theorem H_deriv₂ {z : ℝ} (hz : z ∈ Ioo 0 R) : HasDerivAt (dz 1 H) (dz 2 H z) z := by
  have h : z ∈ Ioc 0 R := Ioo_subset_Ioc_self hz
  have hb := bi_pos (parameter_pos h).le
  rw [second_param h]
  have hd := (first_deriv (parameter_pos h).le).comp z (parameter_deriv h)
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero _ hb.ne'))] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioc_mem_nhds hz.1 hz.2] with y hy using first_param hy

theorem H_deriv₃ {z : ℝ} (hz : z ∈ Ioo 0 R) : HasDerivAt (dz 2 H) (dz 3 H z) z := by
  have h : z ∈ Ioc 0 R := Ioo_subset_Ioc_self hz
  rw [third_param h]
  have hd : HasDerivAt (secondValue ∘ parameter) (third (parameter z)) z :=
    ((secondValue_deriv _).comp z (parameter_deriv h)).congr_deriv (by unfold third; ring)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioc_mem_nhds hz.1 hz.2] with y hy using second_param hy

theorem scaled_slope_zero : Tendsto (fun z => z * dz 1 H z) (𝓝[>] 0) (𝓝 0) := by
  have h := (slope_equiv.div height_equiv one_ne_zero).mul to_zero
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [wet_eventually, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz h1
  have hp := positive (Ioo_subset_Ioc_self hz)
  have hk := K_pos h1
  simp only [Pi.div_apply]
  field_simp

def defect (z : ℝ) := H z - z * dz 1 H z

theorem defect_deriv {z : ℝ} (hz : z ∈ Ioo 0 R) :
    HasDerivAt defect (-dz 2 H z * z) z :=
  ((H_deriv hz).sub ((hasDerivAt_id' z).mul (H_deriv₂ hz))).congr_deriv (by ring)

def defectFactor (z : ℝ) := 1 + 2 / K z ^ 3

theorem defect_scale_deriv {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => y / K y ^ 2) (defectFactor z / K z ^ 2) z := by
  have hk := K_pos hz
  have h := hz.1
  refine ((hasDerivAt_id' z).div ((K_deriv hz).pow 2) (pow_ne_zero _ hk.ne')).congr_deriv ?_
  simp only [defectFactor, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem defect_equiv :
    Tendsto (fun z => (H z - z * dz 1 H z) * K z ^ 2 / z) (𝓝[>] 0) (𝓝 1) := by
  have h1 : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hf : Tendsto defectFactor (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp K_top).const_div_atTop 2
    unfold defectFactor
    simpa only [add_zero, Function.comp_apply] using h.const_add 1
  have hd : Tendsto defect (𝓝[>] 0) (𝓝 0) := by
    unfold defect
    simpa using to_zero.sub scaled_slope_zero
  have hg : Tendsto (fun y => y / K y ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp K_top)
  have hr := curvature_equiv.div hf one_ne_zero
  rw [div_one] at hr
  have h := HasDerivAt.lhopital_zero_nhdsGT (f' := fun z => -dz 2 H z * z)
    (g' := fun z => defectFactor z / K z ^ 2)
    (wet_eventually.mono fun _ hz => defect_deriv hz)
    (h1.mono fun _ hz => defect_scale_deriv hz)
    (h1.mono fun z hz => by have := K_pos hz; unfold defectFactor; positivity) hd hg
    (hr.congr' (.of_forall fun z => by simp only [Pi.div_apply, div_div_eq_mul_div]))
  exact h.congr' (.of_forall fun z => by unfold defect; rw [div_div_eq_mul_div])

end ThinFilm.Airy
