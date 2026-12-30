module

public import Solution.Orbit.Initial

/-! Lemma 5.1 with the explicit evolution from the coercive form. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
namespace Orbit

theorem pair_error (t : ℝ) {v : Profile} (hv : InV v) :
    ‖inner ℂ (inX v) (path t) - wavePair v‖ ≤
      ‖formOp‖ * ‖smoothSeed t - stationary‖ * ‖second v‖ := by
  have he : inner ℂ (inX v) (path t) - wavePair v =
      inner ℂ (inV v) (formOp (smoothSeed t - stationary)) := by
    rw [map_sub,stationary_eq,inner_sub_right,data_pair hv,smoothSeed,
      formOp_weakInverse,ContinuousLinearMap.adjoint_inner_right,hv.embedding]
  rw [he,← hv.norm,mul_comm _ ‖inV v‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (formOp.le_opNorm _) (norm_nonneg _))

theorem bound : OrbitBound J := by
  obtain ⟨C,hC,hc⟩ := path_norm
  obtain ⟨E,hE,he⟩ := slice_norm
  obtain ⟨F,hF,hf⟩ := seed_bound
  refine ⟨C + E + ‖formOp‖ * F,by positivity,?_⟩
  filter_upwards [Modes.eventually_size,hc,he,hf] with t ht hp hq hr
  have hk := ht.kp
  rw [lift ht.pos]
  constructor
  · apply (add_le_add hp hq).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hk.le
  intro v hv
  apply (pair_error t hv).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hr (norm_nonneg formOp)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)) hk.le

end Orbit

/-- Lemma 5.1 with the actual evolution and the singular input supplied. -/
theorem singular_input : ∃ S J, SingularOrbit S J ∧ Smoothing S ∧ OrbitBound J := by
  exact ⟨Sector.S,Orbit.J,Orbit.singular,Sector.smoothing,Orbit.bound⟩

end ThinFilm
