module

public import Solution.Trace.LinearSource

/-! The linear dry-edge functional and its local decompositions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes

variable {a b : ℝ} {f y : Profile}

def traceIntLin (b : ℝ) (h : Zone b) : V →ₗ[ℂ] ℂ where
  toFun u := ∫ z, traceIntegrand (profileV u) z ∂dx 0 b
  map_add' u v := by
    rw [← integral_add (trace_cutoff h (profileV_in u)).1 (trace_cutoff h (profileV_in v)).1]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 b] with z hz
    have he := profileV_add u v (show z ∈ Icc 0 R from ⟨hz.1.le,hz.2.le.trans h.right.2⟩)
    simp only [traceIntegrand, he, Pi.add_apply, mul_add, add_div]
  map_smul' s v := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 b] with z hz
    have he := profileV_smul s v (show z ∈ Icc 0 R from ⟨hz.1.le,hz.2.le.trans h.right.2⟩)
    simp only [traceIntegrand, he, Pi.smul_apply, smul_eq_mul]
    ring

def traceInt (b : ℝ) (h : Zone b) : V →L[ℂ] ℂ :=
  (traceIntLin b h).mkContinuous (128 * √b / K b) (by
    intro u
    have he := (trace_cutoff h (profileV_in u)).2
    rw [profileV_second] at he
    exact (norm_integral_le_integral_norm _).trans he)

def traceAt (b : ℝ) (h : Zone b) : V →L[ℂ] ℂ :=
  (-map₂ b h.right).comp embedding + traceInt b h

theorem traceAt_repr (h : Zone b) (hf : InV f) :
    traceAt b h (inV f) = -map₂ b h.right (inX f) + ∫ z, traceIntegrand f z ∂dx 0 b := by
  rw [traceAt, add_apply, ContinuousLinearMap.comp_apply, hf.embedding, neg_apply]
  congr 1
  change (∫ z, traceIntegrand (profileV (inV f)) z ∂dx 0 b) = _
  apply integral_congr_ae
  filter_upwards [dx_ae 0 b] with z hz
  rw [traceIntegrand, traceIntegrand, hf.profile ⟨hz.1.le,hz.2.le.trans h.right.2⟩]

theorem traceAt_limit (h : Zone b) (hy : InD y) (hf : InV f) (he : B y = inX f) :
    Tendsto (scaled y) (𝓝[>] 0) (𝓝 (traceAt b h (inV f))) := by
  rw [traceAt_repr h hf, ← trace_repr hy hf he h]
  exact (linear_forcing hy hf he h).limit

theorem traceAt_independent (ha : Zone a) (hb : Zone b) (hf : InV f) :
    traceAt a ha (inV f) = traceAt b hb (inV f) :=
  tendsto_nhds_unique (traceAt_limit ha (solve_in _) hf (solve_B _))
    (traceAt_limit hb (solve_in _) hf (solve_B _))

/-- Lemma 4.2. Construction of the functional on the whole form domain. -/
theorem linear_trace : ∃ ℓ : V →L[ℂ] ℂ, LinearTrace ℓ := by
  obtain ⟨b,hb⟩ := eventually_zone.exists
  refine ⟨traceAt b hb, ?_, ?_⟩
  · intro f hf
    exact ⟨_, solve_in _, solve_B _, traceAt_limit hb (solve_in _) hf (solve_B _)⟩
  · filter_upwards [eventually_zone] with z hz
    refine ⟨hz.size.film.2, -map₂ z hz.right, 128, by norm_num, ?_⟩
    intro f hf
    exact ⟨(trace_cutoff hz hf).1,
      (traceAt_independent hb hz hf).trans (traceAt_repr hz hf),
      fun _ hδ => (trace_cutoff (hz.mono (Ioo_subset_Ioc_self hδ)) hf).2⟩

theorem LinearTrace.limit {ℓ : V →L[ℂ] ℂ} (hℓ : LinearTrace ℓ) (hy : InD y)
    (hf : InV f) (he : B y = inX f) :
    Tendsto (scaled y) (𝓝[>] 0) (𝓝 (ℓ (inV f))) := by
  obtain ⟨u, hu, hu', ht⟩ := hℓ.1 _ hf
  have heq := hu.unique hy (hu'.trans he.symm)
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT Airy.length_pos] with z hz
  rw [scaled, dz_congr 1 heq (Ioo_subset_Icc_self hz)]

end ThinFilm
