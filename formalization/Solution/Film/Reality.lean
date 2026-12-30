module

public import Solution.Film.Mirror

/-! Real data. The bound on complex relative height gives the real
one-sided lower bound only after conjugation invariance has been used. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Airy

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {t z : ℝ}

def Hreal (hp : p.Valid) (u : ℝ → ℝ) (y : Param hp) : RealField :=
  fun t z => (Ht hp (complexify u) y t z).re

def Qreal (hp : p.Valid) (y : Param hp) : RealField :=
  fun t z => (q hp y t z).re

structure Physical (hp : p.Valid) (u : ℝ → ℝ) (y : Param hp)
    extends Ready hp (complexify u) y where
  under : ‖control p (complexify u)‖ < 1

namespace Physical
variable (h : Physical hp u y)
include h

theorem speed (ht : t ∈ p.w.times) : 0 < 1 + u t := by
  have hi := (h.data.sup ht).trans_lt h.under
  rw [complexify,Complex.norm_real,Real.norm_eq_abs] at hi
  linarith [(abs_lt.mp hi).1]

theorem W_real (ht : t ∈ p.w.times) :
    EqOn (star (W hp y t)) (W hp y t) (Icc 0 R) := by
  have hw := h.toFits.solves
  exact h.toReady.uniqueness _ (hw.conjugate hp (fun _ hs => h.speed hs))
    ((hw.1.conjugate hp).2.trans_lt h.proper) t ht

theorem excess_real (ht : t ∈ p.w.times) : EqOn (star (excess p (complexify u) (W hp y) t))
    (excess p (complexify u) (W hp y) t) (Icc 0 R) := by
  rw [← mirror_excess p _ (h.speed ht)]
  intro z hz
  rw [excess,excess,Pi.star_apply,h.W_real ht hz]

theorem ht_real (ht : t ∈ p.w.times) :
    EqOn (star (Ht hp (complexify u) y t)) (Ht hp (complexify u) y t) (Icc 0 R) := by
  intro z hz
  have he := dz_congr 1 (h.excess_real ht) hz
  rw [dz_star] at he
  simp only [Ht,height,Pi.star_apply,Complex.star_def,map_add,Complex.conj_ofReal,he]

theorem ht_cast (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    Ht hp (complexify u) y t z = ↑(Hreal hp u y t z) :=
  (Complex.conj_eq_iff_re.mp (h.ht_real ht hz)).symm

theorem q_cast (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    q hp y t z = ↑(Qreal hp y t z) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rcases hz.1.eq_or_lt with rfl|hz'
  · rw [(q_in hp y t).2.1,map_zero]
  have he := dz_congr 3 (h.ht_real ht) hz
  rw [dz_star] at he
  have hc : conj (Ht hp (complexify u) y t z) = Ht hp (complexify u) y t z :=
    h.ht_real ht hz
  rw [h.toReady.q_eq ht (show z ∈ Ioc 0 R from ⟨hz',hz.2⟩)]
  simp only [flux,complexify,map_add,map_one,map_sub,map_mul,map_pow,hc,he,Complex.conj_ofReal]

theorem lower (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    H z / 2 ≤ Hreal hp u y t z := by
  rcases hz.1.eq_or_lt with rfl|hz'
  · simp [Hreal,Ht,height,edge_zero,(h.toFits.Y_mem ht).2.2.1]
  have hb := h.close t ht z ⟨hz',hz.2⟩
  rw [h.ht_cast ht hz,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hb
  rw [div_eq_inv_mul]
  exact (le_div_iff₀ (positive ⟨hz',hz.2⟩)).mp (by linarith [(abs_le.mp hb).1])

theorem positive_height (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    0 < Hreal hp u y t z := (half_pos (positive hz)).trans_le
      (h.lower ht (Ioc_subset_Icc_self hz))

end Physical
end ThinFilm.Implicit
