module

public import Solution.Log.Integration

/-! A regularized test in V. The subtraction at R preserves the full
right boundary condition and gives an explicit pairing against H. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

variable {a b : ℝ} {p u : Profile}

theorem HOne.of_interior (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt u (p z) z) (hp : MemLp p 2 (dx a b)) :
    HOne a b u p := by
  refine ⟨?_, (dx_ae a b).mono hd, hp⟩
  apply ((HOne.const a b (u a)).ac.add (HOne.antideriv hab hp).ac).congr
  rw [uIcc_of_le hab]
  intro x hx
  rw [Pi.add_apply, primitive, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hc.mono (Icc_subset_Icc le_rfl hx.2))
    (fun z hz => hd z (Ioo_subset_Ioo le_rfl hx.2 hz))
    (memLp_interval hx.1 (hp.mono_measure (dx_le le_rfl hx.2)))]
  abel

theorem wave_slope_prod_cts : ContinuousOn (fun z => H z * dz 1 H z) (Icc 0 R) := by
  intro z hz
  rcases hz.1.eq_or_lt with rfl|h
  · apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, edge_zero, zero_mul]
    have h := (small_log 2).const_mul 4
    rw [mul_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [eventually_size] with x hx
      exact mul_nonneg hx.hp.le (zero_le_one.trans hx.slopeLow)
    filter_upwards [eventually_size] with x hx
    exact (mul_le_mul hx.high hx.slopeHigh (zero_le_one.trans hx.slopeLow)
      (hx.hp.le.trans hx.high)).trans_eq (by ring)
  · apply (wave_continuous z hz).mul
    apply (wave_jet_cts 1 z ⟨h,hz.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds h)] with t ht ht' using ⟨ht',ht.2⟩

namespace LogTest

def gap (δ z : ℝ) := (z+δ)⁻¹ - (R+δ)⁻¹
def trial (δ z : ℝ) := H z ^ 2 * gap δ z
def slopeT (δ z : ℝ) :=
  2 * (H z * dz 1 H z) * gap δ z - H z ^ 2 / (z+δ)^2
def curveT (δ z : ℝ) :=
  2 * (dz 1 H z ^ 2 + H z * dz 2 H z) * gap δ z -
    4 * H z * dz 1 H z / (z+δ)^2 + 2 * H z ^ 2 / (z+δ)^3

variable {δ z : ℝ}

theorem gap_nn (hd : 0 < δ) (hz : z ∈ Icc 0 R) : 0 ≤ gap δ z :=
  sub_nonneg.mpr (by
    simpa only [one_div] using one_div_le_one_div_of_le
      (add_pos_of_nonneg_of_pos hz.1 hd) (add_le_add_left hz.2 δ))

theorem gap_le (hd : 0 < δ) (z : ℝ) : gap δ z ≤ (z+δ)⁻¹ :=
  sub_le_self _ (inv_nonneg.mpr (add_pos length_pos hd).le)

theorem gap_abs (hd : 0 < δ) (hz : z ∈ Icc 0 R) : |gap δ z| ≤ 1/(z+δ) := by
  rw [abs_of_nonneg (gap_nn hd hz), one_div]
  exact gap_le hd _

theorem gap_cts (hd : 0 < δ) : ContinuousOn (gap δ) (Icc 0 R) :=
  ((continuousOn_id.add continuousOn_const).inv₀
    (fun x (hz : x ∈ Icc 0 R) => (add_pos_of_nonneg_of_pos hz.1 hd).ne')).sub continuousOn_const

theorem trial_cts (hd : 0 < δ) : ContinuousOn (trial δ) (Icc 0 R) :=
  (wave_continuous.pow 2).mul (gap_cts hd)

theorem slope_cts (hd : 0 < δ) : ContinuousOn (slopeT δ) (Icc 0 R) :=
  ((continuousOn_const.mul wave_slope_prod_cts).mul (gap_cts hd)).sub
    ((wave_continuous.pow 2).div ((continuousOn_id.add continuousOn_const).pow 2)
      fun _ hz => pow_ne_zero _ (add_pos_of_nonneg_of_pos hz.1 hd).ne')

theorem curve_cts (hd : 0 < δ) : ContinuousOn (curveT δ) (Ioc 0 R) := by
  have hv := wave_continuous.mono Ioc_subset_Icc_self
  have hx : ContinuousOn (fun z => z+δ) (Ioc 0 R) := continuousOn_id.add continuousOn_const
  have hd' (z : ℝ) (hz : z ∈ Ioc 0 R) : z + δ ≠ 0 := (add_pos hz.1 hd).ne'
  have h₁ := wave_jet_cts 1
  have h₂ := wave_jet_cts 2
  exact (((continuousOn_const.mul ((h₁.pow 2).add (hv.mul h₂))).mul
    ((gap_cts hd).mono Ioc_subset_Icc_self)).sub
    (((continuousOn_const.mul hv).mul h₁).div (hx.pow 2) fun _ hz => pow_ne_zero _ (hd' _ hz))).add
    ((continuousOn_const.mul (hv.pow 2)).div (hx.pow 3) fun _ hz => pow_ne_zero _ (hd' _ hz))

theorem gap_deriv (hd : 0 < δ) (hz : 0 < z) :
    HasDerivAt (gap δ) (-1 / (z+δ)^2) z :=
  (((hasDerivAt_id' z).add_const δ).inv (add_pos hz hd).ne').sub_const _

theorem trial_deriv (hd : 0 < δ) (hz : z ∈ Ioo 0 R) :
    HasDerivAt (trial δ) (slopeT δ z) z := by
  apply (((H_deriv hz).pow 2).mul (gap_deriv hd hz.1)).congr_deriv
  norm_num [slopeT, Pi.pow_apply]
  ring

theorem slope_deriv (hd : 0 < δ) (hz : z ∈ Ioo 0 R) :
    HasDerivAt (slopeT δ) (curveT δ z) z := by
  have ht := add_pos hz.1 hd
  have h := (((H_deriv hz).mul (H_deriv₂ hz)).const_mul 2).mul (gap_deriv hd hz.1)
  have h' := ((H_deriv hz).pow 2).div (((hasDerivAt_id' z).add_const δ).pow 2) (pow_ne_zero _ ht.ne')
  apply (h.sub h').congr_deriv
  norm_num [curveT, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

end ThinFilm.LogTest
