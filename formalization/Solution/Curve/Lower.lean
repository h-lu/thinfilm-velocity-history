module

public import Solution.Curve.Polynomial

/-! Estimates from one derivative and uniqueness of primitives on a
closed interval. We will also use them for arbitrary E competitors. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {c : Clock} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g d : ℝ → F}
  {t s : ℝ} {n : ℕ}

theorem Clock.match_values (c : Clock) (h₀ : f c.lo = g c.lo)
    (h : ∀ t ∈ c.J, HasDerivWithinAt f (d t) c.J t)
    (k : ∀ t ∈ c.J, HasDerivWithinAt g (d t) c.J t) : EqOn f g c.J := by
  have he (t : ℝ) (ht : t ∈ c.J) := (h t ht).sub (k t ht)
  intro t ht
  have hs := (convex_Icc c.lo c.hi).norm_image_sub_le_of_norm_derivWithin_le (C := 0)
    (f := f-g) (fun z hz => (he z hz).differentiableWithinAt)
    (fun z hz => by rw [(he z hz).derivWithin (c.ud z hz), sub_self,norm_zero])
    (left_mem_Icc.mpr c.span.le) ht
  simp only [Pi.sub_apply,h₀,sub_self,sub_zero,zero_mul] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)))

theorem Clock.vanish (c : Clock) (h₀ : f c.lo = 0)
    (h : ∀ t ∈ c.J, HasDerivWithinAt f 0 c.J t) : EqOn f 0 c.J :=
  c.match_values (d := fun _ => 0) h₀ h fun _ _ => hasDerivWithinAt_const _ _ _

theorem Clock.width (c : Clock) (ht : t ∈ c.J) (hs : s ∈ c.J) :
    |t-s| ≤ (c.hi - c.lo) ^ (1-c.α) * |t-s| ^ c.α := by
  have hw : |t-s| ≤ c.hi-c.lo := abs_sub_le_iff.mpr
    ⟨sub_le_sub ht.2 hs.1,sub_le_sub hs.2 ht.1⟩
  by_cases h : t = s
  · rw [h,sub_self,abs_zero]
    rw [Real.zero_rpow c.exponent.1.ne',mul_zero]
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hp.le hw (sub_nonneg.mpr c.exponent.2.le))
    (Real.rpow_nonneg (abs_nonneg (t-s)) c.α))
  rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]

def Clock.cost (c : Clock) := 1 + (c.hi-c.lo) ^ (1-c.α)

theorem Clock.cost_pos (c : Clock) : 0 < c.cost :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (sub_nonneg.mpr c.span.le) _)

theorem HolderPath.lower (c : Clock) (hf : HolderPath (n+1) c.α c.J f) :
    HolderPath 0 c.α c.J f ∧ ‖jet 0 c.α c.J f‖ ≤ c.cost * ‖jet (n+1) c.α c.J f‖ := by
  have hp := Real.rpow_nonneg (sub_nonneg.mpr c.span.le) (1-c.α)
  apply Curve.bounds c (mul_nonneg c.cost_pos.le (norm_nonneg _))
  · exact fun _ ht => (hf.sup ht).trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right hp))
  intro t ht s hs
  have h := (convex_Icc c.lo c.hi).norm_image_sub_le_of_norm_derivWithin_le (f := f)
    (fun x hx => (hf.has (by omega) hx).differentiableWithinAt)
    (fun _ hx => (hf.step c.ud).1.sup hx |>.trans (hf.step c.ud).2) hs ht
  rw [Real.norm_eq_abs] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (c.width ht hs) (norm_nonneg _)).trans
  rw [← mul_assoc, mul_comm _ ((c.hi-c.lo)^(1-c.α))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (by positivity)

end ThinFilm
