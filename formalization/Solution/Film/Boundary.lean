module

public import Solution.Film.Flux

/-! Uniform estimates at the dry edge, with explicit time increments
for the trace bootstrap. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit.Ready
open Curve Airy

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t z : ℝ}
variable (h : Ready hp u y)
include h

theorem B_bound (ht : t ∈ p.w.times) : ‖B (W hp y t)‖ ≤ 1 := by
  have he := (Curve.sup (input hp y) ht).trans h.bounded
  rw [eval_input hp y ht] at he
  exact (norm_snd_le _).trans he

theorem B_diff (hs : s ∈ p.w.times) (ht : t ∈ p.w.times) :
    ‖B (W hp y s) - B (W hp y t)‖ ≤ |s-t|^p.α := by
  have he := holder (input hp y) hs ht
  rw [eval_input hp y hs,eval_input hp y ht] at he
  exact (norm_snd_le _).trans (he.trans (mul_le_of_le_one_left (by positivity) h.bounded))

theorem q_bound (ht : t ∈ p.w.times) : ‖second (q hp y t)‖ ≤ ‖mass p‖ := by
  rw [← (q_in hp y t).norm, q_coord, norm_neg]
  exact ((mass p).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((Curve.sup _ ht).trans h.velocity))

theorem q_diff (hs : s ∈ p.w.times) (ht : t ∈ p.w.times) :
    ‖inV (q hp y s) - inV (q hp y t)‖ ≤ ‖mass p‖*|s-t|^p.α := by
  rw [q_coord,q_coord,neg_sub_neg,norm_sub_rev,← map_sub]
  exact ((mass p).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((holder (tangent hp y) hs ht).trans (mul_le_of_le_one_left (by positivity) h.velocity))
      (norm_nonneg _))

theorem q_point (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    ‖q hp y t z‖ ≤ z * (Real.sqrt z * ‖mass p‖) :=
  ((q_in hp y t).bound hz).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.q_bound ht) (Real.sqrt_nonneg _)) hz.1)

theorem q_over_h (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    ‖q hp y t z / Ht hp u y t z‖ ≤ z/H z * Real.sqrt z * (2*‖mass p‖) := by
  have hh := positive hz
  rw [norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hh) (h.lower ht hz)).trans
  apply (div_le_div_of_nonneg_right (h.q_point ht (Ioc_subset_Icc_self hz)) (half_pos hh).le).trans_eq
  field_simp

theorem contact_rate (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) (he : Lift.delta p z = 0) :
    ‖Ht hp u y t z / (H z : ℂ) - speedRoot u t‖ ≤ graphConstant * (z/H z) := by
  have hw := (W_mem hp y).1.dom ht
  have hh := positive hz
  have hn := Lift.wave_ne hz
  rw [Ht,h.toFits.ht_eq ht,h.toFits.root ht,Lift.ht_eq hp _ hw (Ioc_subset_Icc_self hz)]
  have hP : dz 1 (liftP p) z = Modes.wave z := sub_eq_zero.mp he
  rw [hP,show (H z : ℂ) = Modes.wave z from rfl,
    show ∀ a b : ℂ, (Modes.wave z + (a * Modes.wave z + b)) / Modes.wave z - (1+a) =
      b / Modes.wave z by intros; field_simp; ring,norm_div,Modes.wave,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hw.graph_est hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right graphConstant_pos.le (h.B_bound ht)) hz.1.le)) hh.le

theorem velocity_eq (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    Ht hp u y t z ^ 2 * dz 3 (Ht hp u y t) z - (1+u t) = q hp y t z / Ht hp u y t z := by
  have hn := h.nonzero ht hz
  rw [h.q_eq ht hz,flux]
  field_simp

theorem boundary : EdgeBehavior p.w u (Ht hp u y) (q hp y) := by
  refine ⟨⟨1+‖mass p‖,by positivity,?_⟩,?_,?_⟩
  · filter_upwards [wet_eventually] with z hz
    intro t ht
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hz.1,Real.rpow_one,← Real.sqrt_eq_rpow]
    apply (h.q_point ht (Ioo_subset_Icc_self hz)).trans
    rw [← mul_assoc,mul_comm _ ‖mass p‖]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hz.1.le (Real.sqrt_nonneg _))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl := inv_wave_limit.const_mul graphConstant
    rw [mul_zero] at hl
    filter_upwards [wet_eventually,Lift.delta_zero hp,hl.eventually_lt_const hε] with z hz hd he
    intro t ht
    rw [dist_comm,dist_eq_norm]
    exact (h.contact_rate ht (Ioo_subset_Ioc_self hz) hd).trans_lt he
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl := (inv_wave_limit.mul (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id (x := (0:ℝ))).sqrt)).mul_const (2*‖mass p‖)
    rw [zero_mul,zero_mul] at hl
    filter_upwards [wet_eventually,hl.eventually_lt_const hε] with z hz he
    intro t ht
    rw [dist_comm,dist_eq_norm,h.velocity_eq ht (Ioo_subset_Ioc_self hz)]
    exact (h.q_over_h ht (Ioo_subset_Ioc_self hz)).trans_lt he

end ThinFilm.Implicit.Ready
