module

public import Solution.Regular.Recover

/-! Full regularity of the real film. The one-sided derivatives at the
moving cut use the same within-interval convention as the statement. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit.Physical
open Airy

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {a z t : ℝ}

theorem levels_zero (hp : p.Valid) (u : ℝ → ℝ) (y : Param hp) (t : ℝ) (g k : Field) :
    EqOn (Hreal hp u y t)
      (Complex.reCLM ∘ levels (Ht hp (complexify u) y) g k 0 t) (Icc a R) := by
  simp only [levels,dz,iteratedDerivWithin_zero]
  exact fun _ _ => rfl

variable (h : Physical hp u y)
include h

theorem regular : RegularFilm p.w (Hreal hp u y) (Qreal hp y) := by
  refine ⟨fun _ ht => ⟨h.toFits.h_sobolev ht,q_sobolev hp y _⟩,
    h.toFits.h_time,q_time hp y,fun a ha => ?_⟩
  obtain ⟨g,k,hc,hs⟩ := h.toReady.chain ha
  refine ⟨fun _ ht => (hs _ ht).re_sobolev ha.2 (levels_zero hp u y _ g k),?_⟩
  apply continuousOn_pi.mpr
  intro j
  have hl := (hc j (Nat.le_of_lt_succ j.isLt)).square ha.2
  exact ((Complex.reCLM.compLpL 2 (dx a R)).continuous.comp_continuousOn hl).congr
    (fun _ ht => (hs _ ht).re_jet ha.2 (levels_zero hp u y _ g k) j)

theorem real_jet (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) {j : ℕ} (hj : j ≤ 3) :
    dz j (Ht hp (complexify u) y t) z = ↑(dz j (Hreal hp u y t) z) := by
  obtain ⟨a,ha,haz⟩ := exists_between hz.1
  have ha' : a ∈ Ioo 0 R := ⟨ha,haz.trans_le hz.2⟩
  obtain ⟨g,k,_,hs⟩ := h.toReady.chain ha'
  have he := (hs _ ht).re_eq ha'.2 (levels_zero hp u y t g k) (show j < 5 by omega)
    (show z ∈ Icc a R from ⟨haz.le,hz.2⟩)
  have hr := dz_congr j (h.ht_real ht) (Ioc_subset_Icc_self hz)
  rw [dz_star] at hr
  rw [dz_local j (Hreal hp u y t) ha haz,he]
  have hl : levels (Ht hp (complexify u) y) g k j t = dz j (Ht hp (complexify u) y t) := by
    interval_cases j <;> rfl
  rw [hl]
  exact (Complex.conj_eq_iff_re.mp hr).symm

theorem real_flux (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    Qreal hp y t z = Hreal hp u y t z ^ 3 * dz 3 (Hreal hp u y t) z -
      (1 + u t) * Hreal hp u y t z := by
  have he := h.toReady.q_eq ht hz
  rw [flux,h.q_cast ht (Ioc_subset_Icc_self hz),h.ht_cast ht (Ioc_subset_Icc_self hz),
    h.real_jet ht hz (by decide),complexify] at he
  exact_mod_cast he

end ThinFilm.Implicit.Physical
