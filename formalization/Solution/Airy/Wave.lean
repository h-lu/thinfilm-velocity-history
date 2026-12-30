module

public import Solution.Airy.Coordinate

/-! Exact derivatives on the physical interval. No derivative of the
zero extension across the positive cut is used. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

def scale : ℝ := 2 ^ (-1/3 : ℝ)

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem scale_cube : scale ^ 3 = 1 / 2 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), show (-1:ℝ)/3 * ↑(3:ℕ) = -1 by norm_num]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one, one_div]

def value (t : ℝ) := scale / Bi t ^ 2
def first (t : ℝ) := 2 * scale * deriv Bi t / Bi t
def secondValue (t : ℝ) := 2 * scale * ((deriv Bi t)^2 - t * (Bi t)^2)
def third (t : ℝ) := 2 * scale * (Bi t)^4

theorem value_coord {t : ℝ} (ht : 1 ≤ t) : H (airyZ t) = value t := by
  rw [H, ite_eq_left (coord_bij.mapsTo ht), coord_bij.invOn_invFunOn.1 ht]
  rfl

theorem value_param {z : ℝ} (hz : z ∈ Ioc 0 R) : H z = value (parameter z) := by
  simpa only [coord_parameter hz] using value_coord (parameter_lower hz)

theorem value_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt value (2 * scale * deriv Bi t / Bi t / (-(Bi t)^2)) t := by
  have hb := bi_pos ht
  refine ((hasDerivAt_const t scale).div ((bi_deriv t).pow 2)
    (by exact pow_ne_zero _ hb.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem first_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt first (secondValue t / (-(Bi t)^2)) t := by
  have hb := bi_pos ht
  refine (((bi_second t).const_mul (2 * scale)).div (bi_deriv t) hb.ne').congr_deriv ?_
  unfold secondValue
  field_simp
  ring

theorem secondValue_deriv (t : ℝ) : HasDerivAt secondValue (-(2 * scale) * (Bi t)^2) t := by
  refine ((((bi_second t).pow 2).sub ((hasDerivAt_id' t).mul ((bi_deriv t).pow 2))).const_mul
    (2*scale)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  ring

/-- Compute spatial derivatives using the chart, including the one-sided
derivative at R. Only the values on (0,R] need agree with the chart. -/
private theorem chart_step {n : ℕ} {f : ℝ → ℝ}
    (hf : ∀ z ∈ Ioc 0 R, dz n H z = f (parameter z)) {z v : ℝ} (hz : z ∈ Ioc 0 R)
    (hd : HasDerivAt (f ∘ parameter) v z) : dz (n+1) H z = v := by
  rw [dz, iteratedDerivWithin_succ]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc length_pos z (Ioc_subset_Icc_self hz))
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf z hz)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hz.1)] with y hy hy' using hf y ⟨hy', hy.2⟩

theorem first_param {z : ℝ} (hz : z ∈ Ioc 0 R) :
    dz 1 H z = first (parameter z) := by
  apply chart_step (n := 0) (f := value) (fun y hy => by simpa [dz] using value_param hy) hz
  refine ((value_deriv (parameter_pos hz).le).comp z (parameter_deriv hz)).congr_deriv ?_
  have hb := bi_pos (parameter_pos hz).le
  exact div_mul_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero _ hb.ne'))

theorem second_param {z : ℝ} (hz : z ∈ Ioc 0 R) :
    dz 2 H z = secondValue (parameter z) := by
  apply chart_step (n := 1) (f := first) (fun _ hy => first_param hy) hz
  refine ((first_deriv (parameter_pos hz).le).comp z (parameter_deriv hz)).congr_deriv ?_
  have hb := bi_pos (parameter_pos hz).le
  exact div_mul_cancel₀ _ (neg_ne_zero.mpr (pow_ne_zero _ hb.ne'))

theorem third_param {z : ℝ} (hz : z ∈ Ioc 0 R) :
    dz 3 H z = third (parameter z) := by
  apply chart_step (n := 2) (f := secondValue) (fun _ hy => second_param hy) hz
  refine ((secondValue_deriv _).comp z (parameter_deriv hz)).congr_deriv ?_
  unfold third
  ring

theorem first_coord {t : ℝ} (ht : 1 ≤ t) : dz 1 H (airyZ t) = first t := by
  rw [first_param (coord_bij.mapsTo ht), parameter_coord (zero_le_one.trans ht)]

theorem wave_eq {z : ℝ} (hz : z ∈ Ioc 0 R) : H z ^ 2 * dz 3 H z = 1 := by
  rw [value_param hz, third_param hz, value, third]
  have hb := bi_pos (parameter_pos hz).le
  field_simp
  linarith [scale_cube]

theorem positive {z : ℝ} (hz : z ∈ Ioc 0 R) : 0 < H z := by
  rw [value_param hz, value]
  exact div_pos scale_pos (pow_pos (bi_pos (parameter_pos hz).le) 2)

theorem increasing {z : ℝ} (hz : z ∈ Ioc 0 R) : 0 < dz 1 H z := by
  rw [first_param hz, first]
  exact div_pos (mul_pos (mul_pos two_pos scale_pos) (bi_deriv_pos (parameter_pos hz).le))
    (bi_pos (parameter_pos hz).le)

theorem smooth : ContDiffOn ℝ ∞ H (Ioc 0 R) := by
  intro z hz
  have hb := bi_smooth.contDiffAt.comp z (parameter_smooth hz)
  have h : ContDiffAt ℝ ∞ (value ∘ parameter) z :=
    contDiffAt_const.div (hb.pow 2) (pow_ne_zero _ (bi_pos (parameter_pos hz).le).ne')
  exact h.contDiffWithinAt.congr (fun _ hy => value_param hy) (value_param hz)

theorem edge_zero : H 0 = 0 := by simp [H]

theorem to_zero : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply transfer
  have htop := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp bi_top
  apply ((tendsto_const_nhds (x := scale)).div_atTop htop).congr'
  filter_upwards [eventually_ge_atTop 1] with t ht using (value_coord ht).symm

theorem wave_continuous : ContinuousOn H (Icc 0 R) := by
  intro z hz
  rcases hz.1.eq_or_lt with h|h
  · subst z
    apply ContinuousWithinAt.mono _ (Icc_subset_Ici_self)
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, edge_zero]
    exact to_zero
  · apply (smooth.continuousOn z ⟨h,hz.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds h)] with y hy hy' using ⟨hy',hy.2⟩

theorem reference : Reference :=
  ⟨length_pos, coord_bij, edge_zero, wave_continuous,
    fun _ ht => ⟨bi_pos (zero_le_one.trans ht), value_coord ht⟩, smooth,
    fun _ hz => ⟨positive hz, increasing hz, wave_eq hz⟩⟩

end ThinFilm.Airy
