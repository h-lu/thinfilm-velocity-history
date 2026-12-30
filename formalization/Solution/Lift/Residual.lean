module

public import Solution.Lift.Germs

/-! The cancellation at the edge is performed before passing to X.
In particular, no X representative of H is used. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Lift
open Modes Airy

variable {p : Setting} {z : ℝ}

def delta (p : Setting) (z : ℝ) := dz 1 (liftP p) z - wave z

def residual (p : Setting) (z : ℝ) := Bexpr (liftP p) z - 3 * wave z

theorem delta_cts (hp : p.Valid) : ContinuousOn (delta p) (Icc 0 R) :=
  (admissible hp).slope_cts.sub wave_cts

theorem residual_cts (hp : p.Valid) : ContinuousOn (residual p) (Ioc 0 R) := by
  have hc := wave_cts.mono Ioc_subset_Icc_self
  exact (((hc.pow 3).mul (jet_cts hp 4)).add
    (continuousOn_const.mul (jet_cts hp 1))).sub (continuousOn_const.mul hc)

theorem delta_zero (hp : p.Valid) : ∀ᶠ z in 𝓝[>] 0, delta p z = 0 := by
  filter_upwards [left_jet hp 0] with x h
  simpa [delta,wave,dz, sub_eq_zero] using h

theorem residual_zero (hp : p.Valid) : ∀ᶠ z in 𝓝[>] 0, residual p z = 0 := by
  filter_upwards [delta_zero hp,left_jet hp 3,wet_eventually] with z he he' hz
  have hw : wave z ^ 2 * ↑(dz 3 H z) = 1 := by
    unfold wave; exact_mod_cast wave_eq (Ioo_subset_Ioc_self hz)
  change dz 1 (liftP p) z - wave z = 0 at he
  change wave z ^ 3 * dz (3+1) (liftP p) z + 2 * dz 1 (liftP p) z - 3 * wave z = 0
  rw [he', sub_eq_zero.mp he, pow_succ, mul_right_comm, hw]
  ring

theorem separate {g : Profile} (hg : ∀ᶠ z in 𝓝[>] 0, g z = 0) :
    ∃ b ∈ Ioo 0 R, ∀ x ∈ Ioo 0 b, g x = 0 := by
  obtain ⟨a,ha,h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (s := {z | g z = 0})).mp hg
  obtain ⟨b,hb,hba⟩ := exists_between (lt_min ha length_pos)
  exact ⟨b,⟨hb,(lt_min_iff.mp hba).2⟩,fun _ hx => h
    ⟨hx.1,hx.2.trans (lt_min_iff.mp hba).1⟩⟩

theorem delta_bound (hp : p.Valid) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Ioc 0 R, ‖delta p z‖ ≤ M * z := by
  obtain ⟨b,hb,he⟩ := separate (delta_zero hp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (delta_cts hp)
  refine ⟨max C 1 / b,div_pos (lt_max_of_lt_right zero_lt_one) hb.1,fun z hz => ?_⟩
  rcases lt_or_ge z b with h|h
  · rw [he z ⟨hz.1,h⟩,norm_zero]
    exact mul_nonneg (div_nonneg (le_max_of_le_right zero_le_one) hb.1.le) hz.1.le
  apply (hC _ (Ioc_subset_Icc_self hz)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hb.1]
  exact mul_le_mul (le_max_left ..) h hb.1.le (le_max_of_le_right zero_le_one)

theorem residual_mem (hp : p.Valid) : MemLp (residual p) 2 weight := by
  obtain ⟨b,hb,he⟩ := separate (residual_zero hp)
  have hc := residual_cts hp
  apply (weight_mem ((hc.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
  apply dx_glue (Ioo_subset_Icc_self hb)
  · apply (integrable_zero _ _ _).congr
    filter_upwards [dx_ae 0 b] with x hx
    simp [he x hx]
  · have hs := Icc_subset_Ioc hb.1 (le_refl R)
    exact (memLp_cts (((hc.mono hs).norm.pow 2).div
      ((wave_continuous.mono (Icc_subset_Icc hb.1.le le_rfl)).pow 3)
      (fun _ hx => pow_ne_zero _ (positive (hs hx)).ne'))).integrable (by norm_num)

end ThinFilm.Lift
