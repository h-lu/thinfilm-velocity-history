module

public import Solution.Physical.Equation

/-! Recover the balance of each moving section by projecting the identity
for the excess mass, without differentiating an improper spatial integral. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit.Physical
open Airy

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {t z : ℝ}
  (h : Physical hp u y)
include h

theorem h_cts (ht : t ∈ p.w.times) : ContinuousOn (Hreal hp u y t) (Icc 0 R) :=
  Complex.reCLM.continuous.comp_continuousOn (h.toFits.ht_cts ht)

omit h in
theorem q_cts (hp : p.Valid) (y : Param hp) (t : ℝ) :
    ContinuousOn (Qreal hp y t) (Icc 0 R) :=
  Complex.reCLM.continuous.comp_continuousOn (q_in hp y t).cts

theorem primitive_eq (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    excess p (complexify u) (W hp y) t z =
      ↑((∫ x in (0:ℝ)..z, Hreal hp u y t x) - ∫ x in (0:ℝ)..z, H x) := by
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hz.2
  rw [((h.toFits.excess_law.2 t ht).2.2 _ hz).1,
    ← intervalIntegral.integral_sub (((h.h_cts ht).mono hs).intervalIntegrable_of_Icc hz.1)
      ((wave_continuous.mono hs).intervalIntegrable_of_Icc hz.1),
    ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hz.1]
  intro x hx
  dsimp only
  change Ht hp (complexify u) y t x - _ = _
  rw [Complex.ofReal_sub,h.ht_cast ht (hs hx)]

theorem section_mass (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    HasDerivWithinAt (fun r => ∫ x in (0:ℝ)..z, Hreal hp u y r x)
      (-Qreal hp y t z) p.w.times t := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (((h.toFits.excess_law.2 t ht).2.2 _ hz).2)
  have he (s : ℝ) (hs : s ∈ p.w.times) : (∫ x in (0:ℝ)..z, Hreal hp u y s x) =
      Complex.reCLM (excess p (complexify u) (W hp y) s z) + ∫ x in (0:ℝ)..z, H x := by
    rw [h.primitive_eq hs hz,Complex.reCLM_apply,Complex.ofReal_re,sub_add_cancel]
  exact (hd.add_const (∫ x in (0:ℝ)..z, H x)).congr he (he t ht)

theorem total_mass (ht : t ∈ p.w.times) :
    (∫ z in (0:ℝ)..R, Hreal hp u y t z) = ∫ z in (0:ℝ)..R, H z := by
  have he := h.primitive_eq ht (right_mem_Icc.mpr length_pos.le)
  rw [(h.toFits.Y_mem ht).2.2.2] at he
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp he.symm)

theorem upper (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    Hreal hp u y t z ≤ 2 * H z := by
  have hb := h.close t ht z hz
  rw [h.ht_cast ht (Ioc_subset_Icc_self hz),← Complex.ofReal_div,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  exact (div_le_iff₀ (positive hz)).mp (by linarith [(abs_le.mp hb).2])

end ThinFilm.Implicit.Physical
