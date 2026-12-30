module

public import Solution.Time.Combine
public import Solution.Schauder.Equation

/-! The forward estimate and uniqueness in graph coordinates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {p : Setting} {W Z : Field} {t : ℝ}

theorem InE.Bw_holder (hw : InE p W) (hp : p.Valid) :
    HolderPath 1 p.α p.w.times (Bw W) ∧
      ‖jet 1 p.α p.w.times (Bw W)‖ ≤ ‖(eJet p W).1‖ := by
  have h := hw.2.1.post hp.ud (ContinuousLinearMap.snd ℝ X X)
  have hl : ‖ContinuousLinearMap.snd ℝ X X‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_snd_le x).trans_eq (one_mul _).symm
  exact ⟨h.1,h.2.trans (mul_le_of_le_one_left (norm_nonneg _) hl)⟩

theorem InE.d_holder (hw : InE p W) (hp : p.Valid) :
    HolderPath 1 p.α p.w.times (derivWithin (pivot W) p.w.times) ∧
      ‖jet 1 p.α p.w.times (derivWithin (pivot W) p.w.times)‖ ≤ ‖(eJet p W).2‖ :=
  hw.2.2.step hp.ud

theorem InE.forward (hw : InE p W) (hp : p.Valid) :
    HolderPath 1 p.α p.w.times (parabolic p W) ∧
      ‖jet 1 p.α p.w.times (parabolic p W)‖ ≤ eNorm p W := by
  have hB := hw.Bw_holder hp
  have hd := hw.d_holder hp
  refine ⟨hd.1.add hB.1 hp.ud,(hd.1.add_bound hB.1 hp.ud).trans ?_⟩
  exact (add_le_add hd.2 hB.2).trans_eq (add_comm _ _)

theorem InE₀.initial (hw : InE₀ p W) (hp : p.Valid) :
    pivot W 0 = 0 ∧ Bw W 0 = 0 ∧ derivWithin (pivot W) p.w.times 0 = 0 ∧
    derivWithin (Bw W) p.w.times 0 = 0 := by
  have h := hw.1.2.1.has le_rfl hp.initial
  have h1 := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivWithinAt 0 h
  have h2 := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt 0 h
  rw [hw.2.2.1,map_zero] at h1 h2
  exact ⟨congrArg Prod.fst hw.2.1,congrArg Prod.snd hw.2.1,
    h1.derivWithin (hp.ud _ hp.initial),h2.derivWithin (hp.ud _ hp.initial)⟩

theorem InE₀.forward (hw : InE₀ p W) (hp : p.Valid) :
    InG₀ p (parabolic p W) ∧ ‖jet 1 p.α p.w.times (parabolic p W)‖ ≤ eNorm p W := by
  obtain ⟨hf,hc⟩ := hw.1.forward hp
  obtain ⟨_,hb,hd,hB⟩ := hw.initial hp
  refine ⟨⟨hf,?_,?_⟩,hc⟩
  · change derivWithin (pivot W) p.w.times 0 + Bw W 0 = _
    rw [hd,hb,add_zero]
  have he := (((hw.1.d_holder hp).1.has le_rfl hp.initial).add
    ((hw.1.Bw_holder hp).1.has le_rfl hp.initial)).derivWithin (hp.ud _ hp.initial)
  have hi := hw.2.2.2
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one] at hi
  rw [hi,hB,add_zero] at he
  exact he

theorem InE₀.equation (hw : InE₀ p W) (hp : p.Valid)
    {f : ℝ → X} (hf : EqOn (parabolic p W) f p.w.times) :
    Schauder.Equation p.w.τ f (Bw W) := by
  refine ⟨(hw.initial hp).2.1,fun t ht => ?_⟩
  have h := hw.1.2.2.has (by decide) ht
  rw [← hf ht,parabolic,show B (W t) = Bw W t from rfl,add_sub_cancel_right]
  exact h.congr (fun _ hs => (hw.1.pivot_eq hs).symm) (hw.1.pivot_eq ht).symm

theorem InE₀.unique (hw : InE₀ p W) (hz : InE₀ p Z) (hp : p.Valid) {f : ℝ → X}
    (h : EqOn (parabolic p W) f p.w.times) (h' : EqOn (parabolic p Z) f p.w.times) :
    ∀ t ∈ p.w.times, EqOn (W t) (Z t) (Icc 0 R) :=
  fun _ ht => (hw.1.dom ht).unique (hz.1.dom ht) ((hw.equation hp h).unique (hz.equation hp h') ht)

end ThinFilm
