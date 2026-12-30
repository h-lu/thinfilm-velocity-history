module

public import Solution.Trace.Source

/-! Control of the two modes that make a vanishing contribution to the
linear intercept after the second source estimate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

variable {n : ℕ} {a b z L : ℝ} {y : Profile}

theorem Zone.K_cts (h : Zone b) : ContinuousOn K (Ioc 0 b) :=
  K_cont (fun _ hx => (h.2 _ hx).unit)

theorem Zone.K_ne (h : Zone b) {x : ℝ} (hx : x ∈ Ioc 0 b) : K x ≠ 0 :=
  (h.2 _ hx).kp.ne'

theorem Forcing.third_delta (h : Forcing n b L y) (hn : n ≤ 6) (ha : a ∈ Ioo 0 b) :
    ‖A₃ y b - A₃ y a‖ ≤ 8 * L / (a * K a^(n+1)) := by
  have hs := h.zone
  have hL := h.nonneg
  have ha' : a ∈ Ioo 0 R := ⟨ha.1,ha.2.trans_le hs.right.2⟩
  rw [← variation₃ h.dom ha.1 hs.right.2 ha.2]
  have hi := term_integrable hs ha (link₃ h.dom ha')
  have hm := h.term₃.filter_mono (ae_mono (dx_le ha.1.le (le_refl b)))
  have hc : ContinuousOn (fun z => 4 * L / (z^2*K z^(n+1))) (Ioc 0 b) :=
    continuousOn_const.div ((continuousOn_id.pow 2).mul (hs.K_cts.pow _)) fun _ hz =>
      mul_ne_zero (pow_ne_zero _ hz.1.ne') (pow_ne_zero _ (hs.K_ne hz))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (dx_norm_compare (G := fun x => -(8 * L) / (x * K x^(n+1))) ha.2.le hi hm
    (hc.mono (Icc_subset_Ioc ha.1 le_rfl)) (fun _ hx =>
      barrier_deriv (hs.part ha.1 hx) hL (by omega))).trans ?_
  have hb := hs.size.pos
  have hk := hs.size.kp
  rw [neg_div, neg_div, sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem Forcing.third (h : Forcing n b L y) (hn : n ≤ 6) (hz : z ∈ Ioo 0 b) :
    ‖A₃ y z‖ ≤ c₃ h.zone * L / (z * K z^(n+1)) := by
  have ht := h.zone.2 z (Ioo_subset_Ioc_self hz)
  have hp := mul_pos hz.1 (pow_pos ht.kp (n+1))
  have hL := h.nonneg
  have hsmall := ht.small_pow (show n+1 ≤ 7 by omega)
  have hb : ‖A₃ y b‖ ≤ ‖map₃ b h.zone.right‖ * L := by
    rw [← eval₃ h.dom h.zone.right]
    exact ((map₃ b h.zone.right).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h.graph (norm_nonneg _))
  calc
    _ = ‖A₃ y b - (A₃ y b - A₃ y z)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le ..
    _ ≤ ‖map₃ b h.zone.right‖ * L + 8 * L / (z * K z^(n+1)) :=
      add_le_add hb (h.third_delta hn hz)
    _ ≤ _ := by
      rw [c₃, add_mul, add_div]
      apply add_le_add
      · exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (by positivity) hsmall)
      · exact div_le_div_of_nonneg_right (by linarith) hp.le

def remainderCost (h : Zone b) := 12 + 3 * c₃ h

theorem remainderCost_pos (h : Zone b) : 0 < remainderCost h := by
  unfold remainderCost c₃
  positivity

theorem Forcing.outer (h : Forcing n b L y) (hn : n ≤ 6) (hz : z ∈ Ioo 0 b) :
    ‖dz 1 y z - (φ₂ z : ℂ) * A₂ y z‖ ≤ remainderCost h.zone * L * z / K z^n := by
  have hs := h.zone.2 z (Ioo_subset_Ioc_self hz)
  have hx := hz.1
  have hk := hs.kp
  have he : dz 1 y z - (φ₂ z : ℂ) * A₂ y z =
      (φ₁ z : ℂ) * A₁ y z + (φ₃ z : ℂ) * A₃ y z := by
    rw [reconstruct y (Ioo_subset_Ioc_self hs.film)]
    ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hs.φ₁_bound (h.first (Ioo_subset_Ioc_self hz))
    (norm_nonneg _) (by positivity))
    (mul_le_mul hs.φ₃_bound (h.third hn hz) (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [remainderCost, pow_succ]
  field_simp
  ring

end ThinFilm.Modes
