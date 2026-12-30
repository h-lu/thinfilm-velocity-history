module

public import Solution.Graph.WaveLinks

/-! Variation of constants in absolutely continuous coordinates. The
source uses the actual L² representative of By, so the formulas require
no choice of continuous representative of the source. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes

variable {a b : ℝ} {y : Profile}

def source (y : Profile) (z : ℝ) : ℂ := B y z / wave z ^ 3
def term (m : ℝ → ℝ) (y : Profile) (z : ℝ) : ℂ := m z * source y z

theorem S_link (hy : InD y) (ha : a ∈ Ioo 0 R) :
    HOne a R (S y) (fun z => M y z + wave z ^ 2 * source y z) := by
  have h := wave_link ha
  have d := slope_link ha
  have e := curve_link ha
  have t := ha.2.le
  have h₁ := (h.mul h t).mul (hy.third_link ha) t
  have h₂ := (h.mul d t).mul (hy.link ha (show 2 < 4 by decide)) t
  have h₃ := (h.mul e t).mul (hy.link ha (show 1 < 4 by decide)) t
  apply ((h₁.sub h₂).add h₃).change
  filter_upwards [dx_ae a R] with z hz
  have hh : wave z ≠ 0 := wave_complex_ne ⟨ha.1.trans hz.1, hz.2.le⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, M, rowM, fourthRhs, source,
    ← show wave z = (H z : ℂ) from rfl]
  field_simp
  ring

theorem M_link (hy : InD y) (ha : a ∈ Ioo 0 R) :
    HOne a R (M y) (fun z => N y z + wave z * slope z * source y z) := by
  have h := wave_link ha
  have d := slope_link ha
  have e := curve_link ha
  have t := ha.2.le
  have h₁ := (h.mul d t).mul (hy.third_link ha) t
  have h₂ := (d.mul d t).mul (hy.link ha (show 2 < 4 by decide)) t
  have h₃ := ((d.mul e t).sub (reciprocal_link ha)).mul (hy.link ha (show 1 < 4 by decide)) t
  apply ((h₁.sub h₂).add h₃).change
  filter_upwards [dx_ae a R] with z hz
  have hh : wave z ≠ 0 := wave_complex_ne ⟨ha.1.trans hz.1, hz.2.le⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, N, rowN, fourthRhs, source,
    ← show wave z = (H z : ℂ) from rfl]
  field_simp
  ring

theorem N_link (hy : InD y) (ha : a ∈ Ioo 0 R) :
    HOne a R (N y) (fun z => wave z * curve z * source y z) := by
  have h := wave_link ha
  have d := slope_link ha
  have e := curve_link ha
  have t := ha.2.le
  have h₁ := (h.mul e t).mul (hy.third_link ha) t
  have h₂ := ((d.mul e t).add (reciprocal_link ha)).mul (hy.link ha (show 2 < 4 by decide)) t
  have h₃ := (e.mul e t).mul (hy.link ha (show 1 < 4 by decide)) t
  apply ((h₁.sub h₂).add h₃).change
  filter_upwards [dx_ae a R] with z hz
  have hh : wave z ≠ 0 := wave_complex_ne ⟨ha.1.trans hz.1, hz.2.le⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, fourthRhs, source,
    ← show wave z = (H z : ℂ) from rfl]
  field_simp
  ring

theorem link₁ (hy : InD y) (ha : a ∈ Ioo 0 R) : HOne a R (A₁ y) (term μ₁ y) := by
  have t := ha.2.le
  have c := coord_link ha
  have h₁ := (S_link hy ha).sub (c.mul (M_link hy ha) t)
  have h₂ := ((HOne.const a R (1/2)).mul (c.mul c t) t).mul (N_link hy ha) t
  apply (h₁.add h₂).change
  filter_upwards with z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, coord,
    term, μ₁, wave, slope, curve]
  push_cast
  ring

theorem link₂ (hy : InD y) (ha : a ∈ Ioo 0 R) : HOne a R (A₂ y) (term ψ y) := by
  apply ((M_link hy ha).sub ((coord_link ha).mul (N_link hy ha) ha.2.le)).change
  filter_upwards with z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, coord, term, ψ, wave, slope, curve]
  push_cast
  ring

theorem link₃ (hy : InD y) (ha : a ∈ Ioo 0 R) : HOne a R (A₃ y) (term μ₃ y) := by
  apply (N_link hy ha).change
  filter_upwards with z
  simp [term, μ₃, wave, curve]

theorem variation₁ (hy : InD y) (ha : 0 < a) (hb : b ≤ R) (hab : a < b) :
    (∫ z, term μ₁ y z ∂dx a b) = A₁ y b - A₁ y a :=
  ((link₁ hy ⟨ha,hab.trans_le hb⟩).mono le_rfl hb hab.le).integral hab.le

theorem variation₂ (hy : InD y) (ha : 0 < a) (hb : b ≤ R) (hab : a < b) :
    (∫ z, term ψ y z ∂dx a b) = A₂ y b - A₂ y a :=
  ((link₂ hy ⟨ha,hab.trans_le hb⟩).mono le_rfl hb hab.le).integral hab.le

theorem variation₃ (hy : InD y) (ha : 0 < a) (hb : b ≤ R) (hab : a < b) :
    (∫ z, term μ₃ y z ∂dx a b) = A₃ y b - A₃ y a :=
  ((link₃ hy ⟨ha,hab.trans_le hb⟩).mono le_rfl hb hab.le).integral hab.le

end ThinFilm.Modes
