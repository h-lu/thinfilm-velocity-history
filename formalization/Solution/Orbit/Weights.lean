module

public import Solution.Sector.Smoothing
public import Solution.Log.Integration

/-! The two-sided integral comparison for H⁻¹ used in (5.1).
The lower bound also supplies the divergent dissipation at the dry edge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Modes Airy
variable {a b z : ℝ}

def density (z : ℝ) := H z ^ 2 / H z ^ 3
theorem density_eq (z : ℝ) : density z = (H z)⁻¹ := by
  by_cases h : H z = 0
  · simp [density,h]
  unfold density; field_simp

theorem density_cts : ContinuousOn density (Ioc 0 R) :=
  ((wave_continuous.mono Ioc_subset_Icc_self).pow 2).div
    ((wave_continuous.mono Ioc_subset_Icc_self).pow 3) fun _ h => pow_ne_zero _ (positive h).ne'

theorem density_int (ha : 0 < a) (hb : b ≤ R) : Integrable density (dx a b) :=
  (memLp_cts (density_cts.mono (Icc_subset_Ioc ha hb))).integrable (by norm_num)

theorem density_upper (h : Zone b) (ha : a ∈ Ioo 0 b) :
    (∫ z, density z ∂dx a b) ≤ K a ^ 2 := by
  refine (dx_compare (v := fun z => -(K z ^ 2)) ha.2.le
    (density_cts.mono (Icc_subset_Ioc ha.1 h.right.2)) ?_).trans ?_
  swap
  · linarith [sq_nonneg (K b)]
  intro z hz
  have hs := h.part ha.1 hz
  have hk := hs.kp
  have hp := hs.pos
  refine ⟨2/(z*K z),((K_pow_deriv 2 hs.unit).neg.congr_deriv ?_),?_⟩
  · norm_num; field_simp
  rw [density_eq,← one_div,div_le_div_iff₀ hs.hp (by positivity),one_mul]
  exact hs.low

theorem density_lower (h : Zone b) (ha : a ∈ Ioo 0 b) :
    (K a ^ 2 - K b ^ 2) / 4 ≤ ∫ z, density z ∂dx a b := by
  have he : (∫ z, -density z ∂dx a b) ≤ K b ^ 2 / 4 - K a ^ 2 / 4 := by
    apply dx_compare (v := fun z => K z ^ 2 / 4) ha.2.le
      (density_cts.neg.mono (Icc_subset_Ioc ha.1 h.right.2))
    intro z hz
    have hs := h.part ha.1 hz
    have hk := hs.kp
    have hp := hs.pos
    refine ⟨-(1/(2*z*K z)),((K_pow_deriv 2 hs.unit).div_const 4).congr_deriv ?_,?_⟩
    · norm_num; field_simp; norm_num
    rw [Pi.neg_apply,density_eq,neg_le_neg_iff,← one_div]
    exact one_div_le_one_div_of_le hs.hp hs.high
  rw [integral_neg] at he
  linarith

theorem divergent (h : Zone b) :
    Tendsto (fun a => ∫ z, density z ∂dx a b) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [Ioo_mem_nhdsGT h.1,K_top.eventually (eventually_ge_atTop (4*M+K b^2+1))] with a ha hk
  apply le_trans _ (density_lower h ha)
  nlinarith [sq_nonneg (K a - 1/2)]

theorem not_in_X : ¬ MemLp (complexify H) 2 weight := by
  intro hh
  have hi := weight_sq hh
  simp only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
  obtain ⟨b,h⟩ := eventually_zone.exists
  have hf := dx_limit h.1 (show Integrable density (dx 0 b) from
    hi.mono_measure (dx_le le_rfl h.right.2))
  exact not_tendsto_atTop_of_tendsto_nhds hf (divergent h)

def far (t : ℝ) := inX (band t R H)

theorem far_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖far t‖ ≤ C * K t := by
  obtain ⟨b,h⟩ := eventually_zone.exists
  let c := ∫ z, density z ∂dx b R
  refine ⟨√(1 + |c|),by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.1] with t ht
  have hk := (h.2 _ (Ioo_subset_Ioc_self ht)).k1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity),
    far,band_norm ht.1 le_rfl (wave_continuous.mono Ioc_subset_Icc_self)]
  change (∫ z, density z ∂dx t R) ≤ _
  rw [
    ← dx_split (show b ∈ Icc t R from ⟨ht.2.le,h.right.2⟩) (density_int ht.1 le_rfl)]
  have hv : c ≤ |c| * K t^2 := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hk))
  rw [add_mul,one_mul]
  exact add_le_add (density_upper h ht) hv

end ThinFilm.Orbit
