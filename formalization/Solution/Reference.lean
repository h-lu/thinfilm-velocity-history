module

public import Solution.Airy.Defect

/-! The intercept under a change of scale and the complete wave target. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm
namespace Airy

def secantCube (z : ℝ) := H z ^ 3 / (3 * z^3)
def sensitivity (z : ℝ) := H z ^ 2 * (H z - z * dz 1 H z) / z^3

theorem sensitivity_limit : Tendsto sensitivity (𝓝[>] 0) (𝓝 1) := by
  have h := (height_equiv.pow 2).mul defect_equiv
  rw [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz
  have hK := K_pos hz
  have hz' := hz.1
  unfold sensitivity
  field_simp

theorem secantCube_deriv {z : ℝ} (hz : z ∈ Ioo 0 R) :
    HasDerivAt secantCube (-sensitivity z / z) z := by
  have h := hz.1
  refine (((H_deriv hz).pow 3).div ((hasDerivAt_pow 3 z).const_mul 3)
    (by positivity)).congr_deriv ?_
  simp only [sensitivity, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem compare_ordered {δ a b : ℝ} (hδ : δ ≤ R) (ha : 0 < a) (hb : b < δ)
    (hab : a < b) : ∃ c ∈ Ioo 0 δ, secantCube b - secantCube a =
        (Real.log a - Real.log b) * sensitivity c := by
  have hs : Icc a b ⊆ Ioo 0 R := Icc_subset_Ioo ha (hb.trans_le hδ)
  have pd (x : ℝ) (hx : x ∈ Icc a b) := secantCube_deriv (hs hx)
  have ld (x : ℝ) (hx : x ∈ Icc a b) :=
    (hasDerivAt_id' x).log (hs hx).1.ne'
  obtain ⟨c,hc,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope secantCube
    (fun x => -sensitivity x / x) hab (fun x hx => (pd x hx).continuousAt.continuousWithinAt)
    (fun x hx => pd x (Ioo_subset_Icc_self hx)) Real.log (fun x => 1 / x)
    (fun x hx => (ld x hx).continuousAt.continuousWithinAt)
    (fun x hx => ld x (Ioo_subset_Icc_self hx))
  have hc' := ha.trans hc.1
  refine ⟨c, ⟨hc', hc.2.trans hb⟩, ?_⟩
  field_simp at h
  linarith

private theorem compare_any {δ a b : ℝ} (hδ : δ ≤ R) (ha : a ∈ Ioo 0 δ) (hb : b ∈ Ioo 0 δ) :
    ∃ c ∈ Ioo 0 δ, secantCube b - secantCube a =
        (Real.log a - Real.log b) * sensitivity c := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact compare_ordered hδ ha.1 hb.2 h
  · exact ⟨a, ha, by simp⟩
  · obtain ⟨c,hc,h'⟩ := compare_ordered hδ hb.1 ha.2 h
    exact ⟨c,hc,by linarith⟩

theorem scale_shift (β : ℝ) : Tendsto (fun z =>
      ((Real.exp β * H (Real.exp (-β) * z)) ^ 3 - H z ^ 3) / (3 * z ^ 3))
      (𝓝[>] 0) (𝓝 β) := by
  have ht := sensitivity_limit.const_mul β
  rw [mul_one] at ht
  refine tendsto_def.mpr fun s hs => ?_
  have hm : {z | β * sensitivity z ∈ s} ∈ 𝓝[>] (0:ℝ) := ht hs
  obtain ⟨δ,hδ,hsub⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    (inter_mem hm (Ioo_mem_nhdsGT length_pos))
  have hle : δ ≤ R := by
    by_contra! h
    exact lt_irrefl R (hsub (show R ∈ Ioo 0 δ from ⟨length_pos,h⟩)).2.2
  have he := Real.exp_pos (-β)
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (div_pos hδ he)] with z hz hz'
  have h1 : Real.exp (-β) * z ∈ Ioo 0 δ :=
    ⟨mul_pos he hz.1, by rw [mul_comm]; exact (lt_div_iff₀ he).mp hz'.2⟩
  obtain ⟨c,hc,hc'⟩ := compare_any hle hz h1
  rw [Real.log_mul he.ne' hz.1.ne', Real.log_exp, show Real.log z - (-β + Real.log z) = β by ring]
    at hc'
  have hval : ((Real.exp β * H (Real.exp (-β) * z)) ^ 3 - H z ^ 3) / (3 * z ^ 3)
      = β * sensitivity c := by
    rw [← hc', secantCube, secantCube, Real.exp_neg]
    have hp := Real.exp_pos β
    have hzp := hz.1
    field_simp
  rw [Set.mem_preimage, hval]
  exact (hsub hc).1

end Airy
open Airy

/-- §2.1. Airy normalization, the wave, all four equivalents (2.1) and the scale shift. -/
theorem reference_wave :
    (∀ x, Summable (airyTerm 0 x) ∧ Summable (airyTerm 1 x)) ∧
    (∀ f ∈ ({Ai, Bi} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧
      ∀ x, iteratedDeriv 2 f x = x * f x) ∧
    (∀ x, Ai x * deriv Bi x - deriv Ai x * Bi x = 1 / Real.pi) ∧ Reference ∧
    Tendsto (fun z => H z / (z * K z)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => dz 1 H z / K z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => -dz 2 H z * z * K z ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z => (H z - z * dz 1 H z) * K z ^ 2 / z) (𝓝[>] 0) (𝓝 1) ∧
    ∀ β : ℝ, Tendsto (fun z =>
      ((Real.exp β * H (Real.exp (-β) * z)) ^ 3 - H z ^ 3) / (3 * z ^ 3))
      (𝓝[>] 0) (𝓝 β) := by
  exact ⟨fun x => ⟨term_summable 0 x, term_summable 1 x⟩, both_solutions,
    wronskian, reference, height_equiv, slope_equiv, curvature_equiv, defect_equiv, scale_shift⟩

end ThinFilm
