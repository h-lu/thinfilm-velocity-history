module

public import Solution.Response.Duhamel

/-! Conjugation invariance for the semigroup and its singular seed.
The stationary solution is obtained as a limit of real truncated data
in the form-domain coordinates, with no H ∈ X assumption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Modes Airy Sector
variable {s t : ℝ}

theorem far_real (ht : 0 < t) : mirror (far t) = far t := by
  rw [far,mirror_inX (band_lp ht le_rfl (wave_continuous.mono Ioc_subset_Icc_self))]
  congr 1
  ext1 z
  by_cases hz : z ∈ Ioo t R
  · simp [band,hz,complexify]
  simp [band,hz]

theorem truncation (ht : Zone t) : ‖stationary - weakInverse (far t)‖ ≤ 8*√t := by
  let d := stationary - weakInverse (far t)
  have hv := profileV_in d
  have he : ‖inner ℂ d (formOp d)‖ ≤ 8*√t*‖d‖ := by
    have hh := near hv ht
    rw [← hv.embedding,← hv.norm,inV_profileV,← data_pair hv,inV_profileV] at hh
    change ‖inner ℂ d (formOp (stationary - weakInverse (far t)))‖ ≤ _
    rw [map_sub,stationary_eq,formOp_weakInverse,inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right]
    exact hh
  have hm := (formOp_coercive d).trans ((Complex.re_le_norm _).trans he)
  change ‖d‖ ≤ _
  rcases (norm_nonneg d).eq_or_lt with h|h
  · rw [← h]; positivity
  rw [sq] at hm
  exact le_of_mul_le_mul_right hm h

theorem seed_real : mirror seed = seed := by
  have hl : Tendsto (fun t => weakInverse (far t)) (𝓝[>] 0) (𝓝 stationary) := by
    have hh := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (continuousAt_id (x := (0:ℝ)))).sqrt.const_mul 8
    simp only [id_eq,Real.sqrt_zero,mul_zero] at hh
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact .of_forall fun _ => norm_nonneg _
    filter_upwards [eventually_zone] with s hs
    rw [norm_sub_rev]
    exact truncation hs
  have he : Tendsto (fun t => inverseX (far t)) (𝓝[>] 0) (𝓝 seed) :=
    (embedding.continuous.tendsto _).comp hl
  apply tendsto_nhds_unique ((mirror.continuous.tendsto _).comp he)
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply,mirror_inverse,far_real hs]

theorem orbit_has (x : X) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => inverseX (S r x)) (-S s x) (Icc 0 t) s := by
  have he (r : ℝ) := Schauder.inverse_comm r x
  simp_rw [he]
  rcases hs.1.eq_or_lt with rfl|h
  · rw [S_zero,one_apply_eq_self]
    exact (generator_lower x).mono Icc_subset_Ici_self
  exact (on_inverse h x).hasDerivWithinAt

theorem S_real (x : X) (ht : 0 ≤ t) : mirror (S t x) = S t (mirror x) := by
  have he : Schauder.Equation t 0 (fun s => mirror (S s x) - S s (mirror x)) := by
    refine ⟨by dsimp only; rw [S_zero,one_apply_eq_self,one_apply_eq_self,sub_self],?_⟩
    intro s hs
    have hd := mirror.hasFDerivAt.comp_hasDerivWithinAt s (orbit_has x hs)
    simp only [Function.comp_def,mirror_inverse,map_neg] at hd
    simp only [map_sub,Pi.zero_apply,zero_sub]
    exact (hd.sub (orbit_has (mirror x) hs)).congr_deriv (by abel)
  exact sub_eq_zero.mp (Schauder.homogeneous he (right_mem_Icc.mpr ht))

theorem path_real (ht : 0 < t) : mirror (path t) = path t := by
  apply inverseX_injective
  rw [← mirror_inverse,path,← op_eval,SD ht,S_real seed ht.le,seed_real]

end ThinFilm.Orbit
