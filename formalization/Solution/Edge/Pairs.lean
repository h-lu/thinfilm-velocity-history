module

public import Solution.Prescribed

/-! Paired scalar estimates. Taking d = |s-t|^α controls a time
increment. A comparison with the initial state uses d = 1. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge

structure Bound (d C : ℝ) (x y : ℂ) : Prop where
  step : 0 ≤ d
  left : ‖x‖ ≤ C
  right : ‖y‖ ≤ C
  diff : ‖x-y‖ ≤ C*d

namespace Bound
variable {d C D : ℝ} {x y u v : ℂ}

theorem nn (h : Bound d C x y) : 0 ≤ C := (norm_nonneg _).trans h.left

theorem mono (h : Bound d C x y) (hc : C ≤ D) : Bound d D x y :=
  ⟨h.step,h.left.trans hc,h.right.trans hc,h.diff.trans (mul_le_mul_of_nonneg_right hc h.step)⟩

theorem const (hd : 0 ≤ d) (x : ℂ) : Bound d ‖x‖ x x :=
  ⟨hd,le_rfl,le_rfl,by rw [sub_self,norm_zero]; positivity⟩

theorem add (h : Bound d C x y) (k : Bound d D u v) : Bound d (C+D) (x+u) (y+v) := by
  refine ⟨h.step,(norm_add_le ..).trans (add_le_add h.left k.left),
    (norm_add_le ..).trans (add_le_add h.right k.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add h.diff k.diff)

theorem scale (h : Bound d C x y) (a : ℂ) : Bound d (‖a‖*C) (a*x) (a*y) := by
  refine ⟨h.step,?_,?_,?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.left (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h.right (norm_nonneg _)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.diff (norm_nonneg _)

theorem divide (h : Bound d C x y) (a : ℂ) : Bound d (C/‖a‖) (x/a) (y/a) := by
  refine ⟨h.step,?_,?_,?_⟩
  · rw [norm_div]; exact div_le_div_of_nonneg_right h.left (norm_nonneg _)
  · rw [norm_div]; exact div_le_div_of_nonneg_right h.right (norm_nonneg _)
  rw [← sub_div,norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.diff (norm_nonneg _)

theorem mul (h : Bound d C x y) (k : Bound d D u v) : Bound d (2*C*D) (x*u) (y*v) := by
  have hh : C*D ≤ 2*C*D := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg h.nn k.nn) (by norm_num)
  refine ⟨h.step,?_,?_,?_⟩
  · rw [norm_mul]; exact (mul_le_mul h.left k.left (norm_nonneg _) h.nn).trans hh
  · rw [norm_mul]; exact (mul_le_mul h.right k.right (norm_nonneg _) h.nn).trans hh
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h.diff k.left (norm_nonneg _) (mul_nonneg h.nn h.step))
    (mul_le_mul h.right k.diff (norm_nonneg _) h.nn)).trans_eq (by ring)

theorem sq (h : Bound d C x y) : Bound d (2*C^2) (x^2) (y^2) := by
  rw [pow_two,pow_two,pow_two,← mul_assoc]
  exact h.mul h

theorem cube (h : Bound d C x y) : Bound d (4*C^3) (x^3) (y^3) := by
  rw [pow_succ x,pow_succ y]
  exact (h.sq.mul h).mono (by apply le_of_eq; ring)

theorem shifted (h : Bound d C x y) :
    Bound d (3+2*C) (3+2*x) (3+2*y) := by
  have he := (const h.step 3).add (h.scale 2)
  norm_num at he
  exact he

theorem inv_shift (h : Bound d C x y) (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    Bound d (2+4*C) (1+x)⁻¹ (1+y)⁻¹ := by
  have ht {a : ℂ} (ha : ‖a‖ ≤ 1/2) : 1+a ≠ 0 ∧ ‖(1+a)⁻¹‖ ≤ 2 := by
    have hh : (1:ℝ)/2 ≤ ‖1+a‖ := by
      have e := norm_sub_norm_le (1:ℂ) (-a)
      rw [norm_one,norm_neg,sub_neg_eq_add] at e
      linarith
    have hn : 0 < ‖1+a‖ := by linarith
    refine ⟨norm_pos_iff.mp hn,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ hn]
    linarith
  obtain ⟨hn,h₁⟩ := ht hx
  obtain ⟨hm,h₂⟩ := ht hy
  have hc := h.nn
  refine ⟨h.step,h₁.trans (by linarith),h₂.trans (by linarith),?_⟩
  rw [show (1+x)⁻¹ - (1+y)⁻¹ = (1+x)⁻¹*(1+y)⁻¹*(y-x) by field_simp; ring,
    norm_mul,norm_mul,norm_sub_rev y]
  apply (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)) h.diff
    (norm_nonneg _) (by norm_num)).trans
  nlinarith [h.step]

end Bound
end ThinFilm.Edge
