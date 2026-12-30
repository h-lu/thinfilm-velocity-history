module

public import Solution.Sampling.Line

/-! The symmetric difference divided by ε converges to twice the
derivative. Use the norm of the nonzero derivative as the lower constant. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

theorem symmetric_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hd : HasDerivAt f v 0) (hv : v ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖v‖ * ε ≤ ‖f ε - f (-ε)‖ := by
  have hn : HasDerivAt (fun t => -t) (-1) (0:ℝ) := (hasDerivAt_id' _).neg
  have hd' : HasDerivAt f v (-(0:ℝ)) := by rwa [neg_zero]
  have hs := (hd.sub (hd'.scomp 0 hn)).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hlt : ‖v‖ < ‖v - (-1:ℝ) • v‖ := by
    rw [neg_smul,one_smul,sub_neg_eq_add,← two_smul ℝ v,norm_smul]
    norm_num
    linarith [norm_pos_iff.mpr hv]
  filter_upwards [hs.norm.eventually_const_lt hlt,self_mem_nhdsWithin] with ε he hε
  have hpos : 0 < ε := hε
  simp only [Pi.sub_apply,Function.comp_apply,neg_zero,sub_self,zero_add,sub_zero] at he
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hpos.le,inv_mul_eq_div] at he
  exact ((lt_div_iff₀ hpos).mp he).le

namespace Chart

variable {p : Setting} {hp : p.Valid} {b : ℝ} {D : Finset ℝ} (C : Chart hp b D) (a : Data D)

theorem vanishes {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    VanishesSmoothly (fun ε => C.historyAt (f ε • a)) := by
  intro k δ hδ
  have ht := (line_d a).continuousAt.tendsto
  rw [zero_smul] at ht
  exact (C.coeff_lim.comp (ht.comp hf)).eventually (C.family.small hδ k)

theorem contrast (hb : Zone b) (hD : Delays p.w D) (d : ↥D) (hne : a.2 d ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ε • a ∈ C.e.target ∧ (-ε) • a ∈ C.e.target ∧
      c * ε ≤ ‖Terminal.terminal hp (C.coordinate (ε • a)) -
        Terminal.terminal hp (C.coordinate ((-ε) • a))‖ := by
  have hl := Variation.terminal_ne hp (C.family.input hp (C.direction a)) (hD.time d.property)
    hb (ne_of_eq_of_ne (C.linear_reading a hb hD d) hne)
  refine ⟨_,norm_pos_iff.mpr hl,?_⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  exact ((C.line_mem a).filter_mono nhdsWithin_le_nhds).and
    (((hn.eventually (C.line_mem a)).filter_mono nhdsWithin_le_nhds).and
      (symmetric_lower (C.terminal_d a) hl))

end Chart
end ThinFilm
