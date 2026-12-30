module

public import Solution.Edge.Source

/-! Estimates for the three scalar arguments of the source. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z C : ℝ}

def Scale (hp : p.Valid) (y : Param hp) (s t d C z : ℝ) (i : ℕ) :=
  Bound d (C*z/K z^i) (r hp y s z) (r hp y t z)

theorem Scale.square_den {i : ℕ} (h : Scale hp y s t d C z i) (hz : Size z) (hc : 0 ≤ C) :
    Bound d (4*C/(z*K z^(i+2))) (r hp y s z/wave z^2) (r hp y t z/wave z^2) := by
  have hx := hz.pos
  have hk := hz.kp
  have hh := hz.hp
  apply (Bound.divide h (wave z^2)).mono
  rw [norm_pow,wave,Complex.norm_of_nonneg hh.le,pow_add]
  have h₂ : z^2*K z^2 ≤ 4 * H z^2 := by
    simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) hz.low 2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ hc]

namespace Step
variable (h : Step hp u y s t d)
include h

theorem first (hz : z ∈ Ioc 0 R) : Scale hp y s t d graphConstant z 0 := by
  have hg := graphConstant_pos.le
  have he {a : ℝ} (ha : a ∈ p.w.times) : ‖r hp y a z‖ ≤ graphConstant*z :=
    (((W_mem hp y).1.dom ha).graph_est hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg (h.ready.B_bound ha)) hz.1.le)
  rw [Scale,pow_zero,div_one]
  refine ⟨h.nn,he h.left.1,he h.right.1,?_⟩
  rw [← h.r_sub (Ioc_subset_Icc_self hz),mul_right_comm]
  exact ((((W_mem hp y).1.dom h.left.1).sub ((W_mem hp y).1.dom h.right.1)).graph_est hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.graph hg) hz.1.le)

theorem ratio_bound (hz : Size z) :
    Bound d (2*graphConstant) (r hp y s z/wave z) (r hp y t z/wave z) := by
  have he := h.first (Ioo_subset_Ioc_self hz.film)
  have hg := graphConstant_pos
  apply (Bound.divide he (wave z)).mono
  rw [pow_zero,div_one,wave,Complex.norm_of_nonneg hz.hp.le,div_le_iff₀ hz.hp]
  have hh := (le_mul_of_one_le_right hz.pos.le (by linarith [hz.large] : 1 ≤ K z)).trans hz.low
  exact (mul_le_mul_of_nonneg_left hh hg.le).trans_eq (by ring)

theorem q_bound (hz : Size z) {n : ℕ} (hn : n ≤ 6) :
    Bound d (8*‖mass p‖/(z^2*K z^n)) (q hp y s z/wave z^3) (q hp y t z/wave z^3) := by
  have hx := hz.pos
  have hk := hz.kp
  have he {f : Profile} (hf : InV f) :
      ‖f z/wave z^3‖ ≤ 8 * ‖second f‖ / (z^2 * K z^n) := by
    rw [norm_div,norm_pow,wave,Complex.norm_of_nonneg hz.hp.le]
    apply (hz.source_point hf).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hz.large]) hn) (by positivity))
  have hl {a : ℝ} (ha : a ∈ p.w.times) : ‖q hp y a z/wave z^3‖ ≤ 8*‖mass p‖/(z^2*K z^n) :=
    (he (q_in hp y a)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h.ready.q_bound ha) (by norm_num)) (by positivity))
  refine ⟨h.nn,hl h.left.1,hl h.right.1,?_⟩
  rw [← sub_div,div_mul_eq_mul_div,mul_assoc 8]
  exact (he ((q_in hp y s).sub (q_in hp y t))).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.flux (by norm_num)) (by positivity))

end Step
end ThinFilm.Edge
