module

public import Solution.Log.DifferenceNorm

/-! Split the trace at δ=tK(t)³. Both the form-domain error and the
pivot-space error are of order K(t)^(3/2). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.LogTest
open Airy Modes
variable {t b : ℝ}

def splitAt (t : ℝ) := t * K t ^ 3
def scale (t : ℝ) := K t * √(K t)

theorem small (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0 : ℝ), splitAt t ∈ Ioo 0 b := by
  filter_upwards [eventually_size, (small_log 3).eventually_lt_const hb] with t h hs
  exact ⟨mul_pos h.pos (pow_pos h.kp _),hs⟩

theorem scale_pos (h : Size t) : 0 < scale t := mul_pos h.kp (Real.sqrt_pos.mpr h.kp)
theorem scale_sq (h : Size t) : scale t ^ 2 = K t ^ 3 := by
  rw [scale,mul_pow,Real.sq_sqrt h.kp.le,pow_succ _ 2]

theorem scale_eq (h : Size t) : scale t = √3 * √(Real.log (1/t)) := by
  rw [← Real.sqrt_mul (by norm_num), ← K_cube h.unit, ← scale_sq h, Real.sqrt_sq (scale_pos h).le]

theorem scale_ge (h : Size t) : K t ≤ scale t :=
  le_mul_of_one_le_right h.kp.le (Real.one_le_sqrt.mpr h.k1)

theorem root (h : Size t) : √(splitAt t) = √t * scale t := by
  rw [splitAt,Real.sqrt_mul h.pos.le,← scale_sq h,Real.sqrt_sq (scale_pos h).le]

theorem ksmall (h : Size t) (hd : Size (splitAt t)) : K (splitAt t) ≤ K t :=
  K_anti h.pos hd.unit.2 (le_mul_of_one_le_right h.pos.le (by linarith [h.k3]))

theorem klarge (h : Size t) (hd : Size (splitAt t)) : K t ≤ 2 * K (splitAt t) := by
  have he : splitAt t ≤ √t := calc
    _ = √t * (√t * K t^3) := by rw [← mul_assoc,Real.mul_self_sqrt h.pos.le]; rfl
    _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) h.sqrt
  have hl := (pow_le_pow_left₀ hd.pos.le he 2).trans_eq (Real.sq_sqrt h.pos.le)
  have hl' := Real.log_le_log (by exact one_div_pos.mpr h.pos)
    (one_div_le_one_div_of_le (pow_pos hd.pos 2) hl)
  rw [one_div,one_div,Real.log_inv,Real.log_inv,Real.log_pow] at hl'
  have hm : K t ^ 3 ≤ 2 * K (splitAt t) ^ 3 := by
    rw [K_cube h.unit,K_cube hd.unit,one_div,one_div,Real.log_inv,Real.log_inv]
    norm_num at hl'
    linarith
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  simp only [mul_pow]
  linarith [hd.k3]

theorem root_ratio (h : Size t) (hd : Size (splitAt t)) :
    √t * K t * (K (splitAt t)^2 / √(splitAt t)) ≤ scale t := by
  rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr hd.pos),root h]
  calc
    _ ≤ √t * K t * K t^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.kp.le (ksmall h hd) _) (mul_nonneg (Real.sqrt_nonneg _) h.kp.le)
    _ = √t * (K t ^ 3) := by ring
    _ = _ := by rw [← scale_sq h]; ring

def logCost := |Real.log R| + |Real.log (R+1)| + 4
theorem logCost_pos : 0 < logCost := by unfold logCost; positivity

theorem mass_error (h : Size t) (hd : Size (splitAt t)) :
    |mass (splitAt t) - Real.log (1/t)| ≤ logCost * scale t := by
  have hr := length_pos
  have hp := hd.pos
  have ha := Real.log_le_log hr (le_add_of_nonneg_right hp.le : R ≤ R + splitAt t)
  have hb := Real.log_le_log (add_pos hr hp) (add_le_add_right hd.unit.2.le R)
  have hc : R/(R+splitAt t) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hp.le) (add_pos hr hp).le
  have hc' : 0 ≤ R/(R+splitAt t) := by positivity
  have hk := Real.log_le_sub_one_of_pos h.kp
  have hh := Real.log_nonneg h.k1
  have hl : Real.log (splitAt t) = Real.log t + 3 * Real.log (K t) := by
    rw [splitAt,Real.log_mul h.pos.ne' (pow_ne_zero 3 h.kp.ne'), Real.log_pow]; norm_num
  have hu := scale_ge h
  have hv := le_mul_of_one_le_right
    (by positivity : 0 ≤ |Real.log R| + |Real.log (R+1)| + 1) (h.k1.trans hu)
  rw [mass,hl,one_div,Real.log_inv,abs_le]
  unfold logCost
  constructor <;> linarith [neg_le_abs (Real.log R),le_abs_self (Real.log (R+1)),
    abs_nonneg (Real.log R),abs_nonneg (Real.log (R+1))]

end ThinFilm.LogTest
