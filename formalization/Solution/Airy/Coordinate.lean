module

public import Solution.Airy.Bounded

/-! The spatial change of variables. For calculations at the wet cut we
use the local extension obtained by allowing all positive Airy parameters. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

theorem coord_smooth {t : ℝ} (ht : 0 ≤ t) : ContDiffAt ℝ ∞ airyZ t :=
  (contDiffAt_const.mul ai_smooth.contDiffAt).div bi_smooth.contDiffAt (bi_pos ht).ne'

theorem coord_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt airyZ (-1 / (Bi t)^2) t := by
  refine (((ai_deriv t).const_mul π).div (bi_deriv t) (bi_pos ht).ne').congr_deriv ?_
  congr 1
  have hp := Real.pi_pos
  have h := wronskian t
  field_simp at h
  linear_combination -h

theorem coord_anti : StrictAntiOn airyZ (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun y hy =>
    (coord_deriv hy).continuousAt.continuousWithinAt)
  intro y hy
  have h : 0 ≤ y := interior_subset hy
  have := bi_pos h
  rw [(coord_deriv h).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem coord_pos {t : ℝ} (ht : 0 ≤ t) : 0 < airyZ t := by
  have h : 0 ≤ t+1 := by linarith
  refine lt_of_le_of_lt (le_of_tendsto coord_zero ?_) (coord_anti ht h (by linarith))
  filter_upwards [eventually_ge_atTop (t+1)] with x hx
  exact coord_anti.antitoneOn h (h.trans hx) hx

theorem length_pos : 0 < R := coord_pos zero_le_one

theorem coord_bij : BijOn airyZ (Ici 1) (Ioc 0 R) := by
  have sub : Ici (1:ℝ) ⊆ Ici 0 := Ici_subset_Ici.mpr zero_le_one
  refine ⟨fun t ht => ⟨coord_pos (sub ht), coord_anti.antitoneOn zero_le_one (sub ht) ht⟩,
    coord_anti.injOn.mono sub, ?_⟩
  intro z hz
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (coord_zero.eventually (gt_mem_nhds hz.1))).exists
  have hc : ContinuousOn airyZ (Icc 1 x) :=
    fun y hy => (coord_deriv (zero_le_one.trans hy.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hx hc (show z ∈ Icc (airyZ x) (airyZ 1) from
    ⟨le_of_lt hx', hz.2⟩)
  exact ⟨t,ht.1,ht'⟩

/-- Smooth extension of the inverse across the cut z=R. -/
def parameter (z : ℝ) := Function.invFunOn airyZ (Ici 0) z

theorem parameter_coord {t : ℝ} (ht : 0 ≤ t) : parameter (airyZ t) = t :=
  coord_anti.injOn.leftInvOn_invFunOn ht

theorem coord_parameter {z : ℝ} (hz : z ∈ Ioc 0 R) : airyZ (parameter z) = z := by
  obtain ⟨t,ht,rfl⟩ := coord_bij.surjOn hz
  rw [parameter_coord (zero_le_one.trans ht)]

theorem parameter_lower {z : ℝ} (hz : z ∈ Ioc 0 R) : 1 ≤ parameter z := by
  obtain ⟨t,ht,rfl⟩ := coord_bij.surjOn hz
  rw [parameter_coord (zero_le_one.trans ht)]
  exact ht

theorem parameter_pos {z : ℝ} (hz : z ∈ Ioc 0 R) : 0 < parameter z :=
  zero_lt_one.trans_le (parameter_lower hz)

private theorem parameter_left {t : ℝ} (ht : 0 < t) :
    ∀ᶠ y in 𝓝 t, parameter (airyZ y) = y :=
  (eventually_gt_nhds ht).mono fun _ hy => parameter_coord hy.le

theorem parameter_deriv {z : ℝ} (hz : z ∈ Ioc 0 R) :
    HasDerivAt parameter (-(Bi (parameter z))^2) z := by
  have ht := parameter_pos hz
  have hb := bi_pos ht.le
  have h := ((coord_smooth ht.le).hasStrictDerivAt (coord_deriv ht.le) (by simp)).to_local_left_inverse
    (by exact div_ne_zero (by norm_num) (pow_ne_zero _ hb.ne')) (parameter_left ht)
  rw [coord_parameter hz] at h
  simpa [div_neg] using h.hasDerivAt

theorem parameter_smooth {z : ℝ} (hz : z ∈ Ioc 0 R) : ContDiffAt ℝ ∞ parameter z := by
  have ht := parameter_pos hz
  have hb := bi_pos ht.le
  have h := coord_smooth ht.le
  have hd := coord_deriv ht.le
  have hn : -1 / Bi (parameter z)^2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ hb.ne')
  have hf := hd.hasFDerivAt_equiv hn
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  suffices ContDiffAt ℝ ∞ parameter (airyZ (parameter z)) by rwa [coord_parameter hz] at this
  apply (h.to_localInverse hf hinf).congr_of_eventuallyEq
  rw [← (h.hasStrictDerivAt hd hinf).map_nhds_eq hn, Filter.EventuallyEq, eventually_map]
  filter_upwards [parameter_left ht, (h.hasStrictFDerivAt hf hinf).eventually_left_inverse]
    with y hy hy' using hy.trans hy'.symm

theorem parameter_top : Tendsto parameter (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let t := max b 0
  have ht : 0 ≤ t := le_max_right _ _
  filter_upwards [Ioc_mem_nhdsGT length_pos, Ioo_mem_nhdsGT (coord_pos ht)] with z hz hz'
  have h := coord_anti.lt_iff_gt (parameter_pos hz).le ht
  exact le_trans (le_max_left _ _) (h.mp (by rw [coord_parameter hz]; exact hz'.2 :
    airyZ (parameter z) < airyZ t)).le

theorem wet_eventually : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 R := Ioo_mem_nhdsGT length_pos

theorem transfer {E : Type*} [TopologicalSpace E] {f : ℝ → E} {y : E}
    (h : Tendsto (fun t => f (airyZ t)) atTop (𝓝 y)) : Tendsto f (𝓝[>] 0) (𝓝 y) := by
  apply (h.comp parameter_top).congr'
  filter_upwards [Ioc_mem_nhdsGT length_pos] with z hz
  exact congrArg f (coord_parameter hz)

end ThinFilm.Airy
