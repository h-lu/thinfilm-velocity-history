module

public import Solution.Edge.Analytic

/-! Real measurements. The nonlinear quotient and the relative height
expansion have the same signed one-sided limit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

variable {p : Setting} {hp : p.Valid} {b t z : ℝ}

theorem real_limit {f : Profile} {g : ℝ → ℝ} {c : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 c))
    (he : ∀ z ∈ Ioc 0 R, f z = ↑(g z)) :
    c = ↑c.re ∧ Tendsto g (𝓝[>] 0) (𝓝 c.re) := by
  have hl : Tendsto g (𝓝[>] 0) (𝓝 c.re) := by
    apply ((Complex.reCLM.continuous.tendsto _).comp hf).congr'
    filter_upwards [wet_eventually] with z hz
    rw [Function.comp_apply,he z (Ioo_subset_Ioc_self hz)]
    rfl
  refine ⟨tendsto_nhds_unique hf ?_,hl⟩
  apply ((Complex.ofRealCLM.continuous.tendsto _).comp hl).congr'
  filter_upwards [wet_eventually] with z hz using (he z (Ioo_subset_Ioc_self hz)).symm

theorem nonlinear_limit {u : Profile} {y : Param hp} (h : Ready hp u y)
    (hb : Zone b) (ht : Still p u t) :
    Tendsto (fun z => Q hp y z t) (𝓝[>] (0:ℝ)) (𝓝 (theta hp b y t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_limit p hb)
  · exact .of_forall fun _ => norm_nonneg _
  filter_upwards [Ioo_mem_nhdsGT hb.1] with z hz using error_value h hb ht hz

theorem real_expansion {g : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto (fun z => H z^2 * g z / z^3) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun z => g z * K z^2 / z) (𝓝[>] 0) (𝓝 c) := by
  have he := hf.div (height_equiv.pow 2) (by norm_num)
  rw [one_pow,div_one] at he
  apply he.congr'
  filter_upwards [eventually_zone] with z hz
  have hx := hz.1
  have hk := hz.size.kp
  have hh := hz.size.hp
  rw [Pi.div_apply]
  field_simp

theorem physical_trace (hp : p.Valid) (hb : Zone b) {u : ℝ → ℝ}
    (hu : Small (branch hp) (complexify u)) :
    RealTrace (branch hp) (trace hp b) u := by
  intro t ht
  let y := param hp (control p (complexify u))
  let f := filmH (branch hp) u t
  have h := physical hp hu
  have hs := Still.of_obs h.toReady ht
  have he (z : ℝ) (hz : z ∈ Ioc 0 R) :
      wave z + r hp y t z = (f z : ℂ) := by
    have hh := h.ht_cast hs.1 (Ioc_subset_Icc_self hz)
    rw [hs.height hp _] at hh
    exact hh
  have hl := real_limit (nonlinear_limit h.toReady hb hs)
    (g := fun z => (f z ^ 3-H z ^ 3)/(3*z^3)) (by
      intro z hz
      change cubic z (r hp y t z) = _
      rw [cubic,he z hz,wave]
      push_cast
      rfl)
  refine ⟨hl.1,hl.2,real_expansion (g := fun z => f z-H z) ?_⟩
  apply (real_limit (linear_limit h.toReady hb hs) (g := fun z => H z^2 * (f z-H z)/z^3) ?_).2
  intro z hz
  have hr : dz 1 (W hp y t) z = (f z : ℂ) - (H z : ℂ) :=
    eq_sub_of_add_eq' (he z hz)
  change scaled (W hp y t) z = _
  rw [scaled,hr]
  push_cast
  rfl

end ThinFilm.Edge
