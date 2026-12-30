module

public import Solution.Time.Energy
public import Solution.Time.Integrate

/-! Linearity in the two time topologies, including all initial conditions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {p : Setting} {W Z : Field} {t : ℝ}

theorem Setting.Valid.initial (hp : p.Valid) : (0:ℝ) ∈ p.w.times :=
  left_mem_Icc.mpr hp.1.tau.le

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] {f g y : ℝ → F} {J : Set ℝ} {n j : ℕ} {α : ℝ} {c : ℂ}

theorem HolderPath.combine (hf : HolderPath n α J f) (hg : HolderPath n α J g)
    (hJ : UniqueDiffOn ℝ J) (he : EqOn y (c • f + g) J) :
    HolderPath n α J y ∧ jet n α J y = c • jet n α J f + jet n α J g := by
  have hh := hf.smul hJ c
  refine ⟨(hh.add hg hJ).congr he.symm,?_⟩
  rw [jet_eq he,hh.jet_add hg hJ,hf.jet_smul hJ]

theorem HolderPath.combine_eq (hf : HolderPath n α J f) (hg : HolderPath n α J g)
    (hJ : UniqueDiffOn ℝ J) (he : EqOn y (c • f + g) J) (hj : j ≤ n) (ht : t ∈ J) :
    iteratedDerivWithin j y J t =
      c • iteratedDerivWithin j f J t + iteratedDerivWithin j g J t := by
  have hh := hf.smul hJ c
  rw [iteratedDerivWithin_congr he ht,iteratedDerivWithin_add ht hJ
    ((hh.1 t ht).of_le (by exact_mod_cast hj)) ((hg.1 t ht).of_le (by exact_mod_cast hj)),
    iteratedDerivWithin_const_smul ht hJ c ((hf.1 t ht).of_le (by exact_mod_cast hj))]

end

def Bw (W : Field) (t : ℝ) := B (W t)

theorem InE.pivot_eq (hw : InE p W) (ht : t ∈ p.w.times) :
    pivot W t = inverseX (Bw W t) := (hw.dom ht).inverse.symm

namespace InE

variable (hw : InE p W) (hz : InE p Z)
include hw hz

theorem B_comb (c : ℂ) (ht : t ∈ p.w.times) : B ((c • W + Z) t) = c • B (W t) + B (Z t) := by
  rw [Pi.add_apply,Pi.smul_apply,((hw.dom ht).smul c).B_add (hz.dom ht),(hw.dom ht).B_smul]

theorem pivot_comb (c : ℂ) : EqOn (pivot (c • W + Z)) (c • pivot W + pivot Z) p.w.times := by
  intro t ht
  have he : InD ((c • W + Z) t) := ((hw.dom ht).smul c).add (hz.dom ht)
  rw [pivot,← he.inverse,hw.B_comb hz c ht,map_add,map_smul,(hw.dom ht).inverse,(hz.dom ht).inverse]
  rfl

theorem graph_comb (c : ℂ) : EqOn (graph (c • W + Z)) (c • graph W + graph Z) p.w.times :=
  fun _ ht => Prod.ext (hw.pivot_comb hz c ht) (hw.B_comb hz c ht)

theorem combine (hp : p.Valid) (c : ℂ) :
    InE p (c • W + Z) ∧ eJet p (c • W + Z) = c • eJet p W + eJet p Z := by
  obtain ⟨hg,eg⟩ := hw.2.1.combine hz.2.1 hp.ud (hw.graph_comb hz c)
  obtain ⟨hv,ev⟩ := hw.2.2.combine hz.2.2 hp.ud (hw.pivot_comb hz c)
  refine ⟨⟨?_,hg,hv⟩,Prod.ext eg ev⟩
  intro t ht
  have he := ((hw.dom ht).smul c).add (hz.dom ht)
  exact ⟨he,he.memX⟩

theorem parabolic_comb (hp : p.Valid) (c : ℂ) :
    EqOn (parabolic p (c • W + Z)) (c • parabolic p W + parabolic p Z) p.w.times := by
  intro t ht
  have he := hw.2.2.combine_eq hz.2.2 hp.ud (hw.pivot_comb hz c) (by decide : 1 ≤ 2) ht
  simp only [iteratedDerivWithin_one] at he
  simp only [Pi.add_apply,Pi.smul_apply,parabolic,he,smul_add]
  rw [show B (c • W t + Z t) = _ from hw.B_comb hz c ht]
  abel

end InE

theorem InE₀.combine (hw : InE₀ p W) (hz : InE₀ p Z) (hp : p.Valid) (c : ℂ) :
    InE₀ p (c • W + Z) := by
  have hg := hw.1.graph_comb hz.1 c
  refine ⟨(hw.1.combine hz.1 hp c).1,?_,?_,?_⟩
  · rw [hg hp.initial,Pi.add_apply,Pi.smul_apply,hw.2.1,hz.2.1,smul_zero,add_zero]
  · have h := hw.1.2.1.combine_eq hz.1.2.1 hp.ud hg (le_refl 1) hp.initial
    simpa only [iteratedDerivWithin_one,hw.2.2.1,hz.2.2.1,smul_zero,add_zero] using h
  rw [hw.1.2.2.combine_eq hz.1.2.2 hp.ud (hw.1.pivot_comb hz.1 c) le_rfl hp.initial,
    hw.2.2.2,hz.2.2.2,smul_zero,add_zero]

end ThinFilm
