module

public import Solution.Trace.OuterModes

/-! The first source bound yields O(K) for A₂. The improved bound makes
its derivative absolutely integrable down to zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

variable {a b z L : ℝ} {y : Profile}

theorem Forcing.middle4_delta (h : Forcing 4 b L y) (ha : a ∈ Ioo 0 b) :
    ‖A₂ y b - A₂ y a‖ ≤ 8 * L * K a := by
  have hs := h.zone
  have ha' : a ∈ Ioo 0 R := ⟨ha.1,ha.2.trans_le hs.right.2⟩
  rw [← variation₂ h.dom ha.1 hs.right.2 ha.2]
  have hi := term_integrable hs ha (link₂ h.dom ha')
  have hm := h.term₂.filter_mono (ae_mono (dx_le ha.1.le (le_refl b)))
  have hc : ContinuousOn (fun z => 8 * L * K z^2 / (z*K z^4)) (Ioc 0 b) :=
    (continuousOn_const.mul (hs.K_cts.pow _)).div (continuousOn_id.mul (hs.K_cts.pow _))
      fun _ hz => mul_ne_zero hz.1.ne' (pow_ne_zero _ (hs.K_ne hz))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (dx_norm_compare (G := fun x => -(8 * L) * K x) ha.2.le hi hm
    (hc.mono (Icc_subset_Ioc ha.1 le_rfl)) ?_).trans ?_
  · intro x hx
    have ht := hs.part ha.1 hx
    have hk := ht.kp
    have hx' := ht.pos
    refine ⟨_, (K_deriv ht.unit).const_mul (-(8*L)), le_of_eq ?_⟩
    field_simp
  have hL := h.nonneg
  have hk := hs.size.kp
  simp only [neg_mul, sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem Forcing.middle4 (h : Forcing 4 b L y) (hz : z ∈ Ioo 0 b) :
    ‖A₂ y z‖ ≤ c₂ h.zone * L * K z := by
  have ht := h.zone.2 z (Ioo_subset_Ioc_self hz)
  have hL := h.nonneg
  have hb : ‖A₂ y b‖ ≤ ‖map₂ b h.zone.right‖ * L := by
    rw [← eval₂ h.dom h.zone.right]
    exact ((map₂ b h.zone.right).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h.graph (norm_nonneg _))
  calc
    _ = ‖A₂ y b - (A₂ y b - A₂ y z)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le ..
    _ ≤ ‖map₂ b h.zone.right‖ * L + 8 * L * K z :=
      add_le_add hb (h.middle4_delta hz)
    _ ≤ _ := by
      rw [c₂, add_mul, add_mul]
      exact add_le_add (le_mul_of_one_le_right (by positivity) ht.k1)
        (mul_le_mul_of_nonneg_right (by linarith) ht.kp.le)

theorem Forcing.middle6_int (h : Forcing 6 b L y) (hz : z ∈ Ioc 0 b) :
    Integrable (term ψ y) (dx 0 z) ∧ (∫ x, ‖term ψ y x‖ ∂dx 0 z) ≤ 8 * L / K z := by
  have ht := h.zone.mono hz
  have hi (a : ℝ) (ha : a ∈ Ioo 0 z) :=
    term_integrable ht ha (link₂ h.dom ⟨ha.1,ha.2.trans_le ht.right.2⟩)
  have hm := h.term₂.filter_mono (ae_mono (dx_le le_rfl hz.2))
  have hc : ContinuousOn (fun x => 8 * L * K x^2 / (x*K x^6)) (Ioc 0 z) :=
    (continuousOn_const.mul (ht.K_cts.pow _)).div (continuousOn_id.mul (ht.K_cts.pow _))
      fun _ hx => mul_ne_zero hx.1.ne' (pow_ne_zero _ (ht.K_ne hx))
  rw [div_eq_mul_inv]
  apply dry_norm_compare (G := fun x => 8 * L * (K x)⁻¹) hz.1 hi hm hc
  · intro x hx
    have hk := (ht.2 x hx).kp
    have hx' := hx.1
    refine ⟨_, (K_inv_deriv (ht.2 _ hx).unit).const_mul (8*L), le_of_eq ?_⟩
    field_simp
  · intro x hx
    have hk := (ht.2 x hx).kp
    have hL := h.nonneg
    positivity

def intercept (b : ℝ) (y : Profile) := -A₂ y b + ∫ x, term ψ y x ∂dx 0 b

theorem Forcing.intercept_bound (h : Forcing 6 b L y) :
    ‖intercept b y‖ ≤ c₂ h.zone * L := by
  have ht := h.zone.size
  have hL := h.nonneg
  rw [intercept]
  refine (norm_add_le ..).trans ?_
  rw [norm_neg, ← eval₂ h.dom h.zone.right, c₂, add_mul]
  apply add_le_add (((map₂ b h.zone.right).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h.graph (norm_nonneg _)))
  refine (norm_integral_le_integral_norm _).trans
    ((h.middle6_int (right_mem_Ioc.mpr ht.pos)).2.trans ?_)
  exact (div_le_self (by positivity) ht.k1).trans (by linarith)

theorem Forcing.middle6 (h : Forcing 6 b L y) (hz : z ∈ Ioo 0 b) :
    ‖A₂ y z + intercept b y‖ ≤ 8 * L / K z := by
  have hi := (h.middle6_int (right_mem_Ioc.mpr h.zone.1)).1
  have he : A₂ y z + intercept b y = ∫ x, term ψ y x ∂dx 0 z := by
    rw [intercept, ← dx_split (Ioo_subset_Icc_self hz) hi, variation₂ h.dom hz.1
      h.zone.right.2 hz.2]
    abel
  rw [he]
  exact (norm_integral_le_integral_norm _).trans (h.middle6_int (Ioo_subset_Ioc_self hz)).2

end ThinFilm.Modes
