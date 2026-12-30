module

public import Solution.Edge.Scales

/-! The two iterations of §4 in a single estimate, for exponents i=0,1. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

def reciprocalCost := 2+4*(2*graphConstant)

def sourceCost (p : Setting) (C : ℝ) :=
  1 + (2*(8*‖mass p‖)*(4*reciprocalCost^3) +
    2*(2*(2*(4*C)^2)*(2*reciprocalCost^2))*(3+2*(2*graphConstant)))

theorem sourceCost_one (p : Setting) (C : ℝ) : 1 ≤ sourceCost p C := by
  have hg := graphConstant_pos
  unfold sourceCost reciprocalCost
  exact le_add_of_nonneg_right (by positivity)

theorem sourceCost_pos (p : Setting) (C : ℝ) : 0 < sourceCost p C :=
  zero_lt_one.trans_le (sourceCost_one p C)

theorem rearrange_cost (p : Setting) (C z k : ℝ) :
    2*(8*‖mass p‖/(z^2*k^2))*(4*reciprocalCost^3) +
      2*(2*(2*(4*C/(z*k))^2)*(2*reciprocalCost^2))*(3+2*(2*graphConstant)) =
        (sourceCost p C - 1) / (z^2*k^2) := by
  unfold sourceCost
  rw [div_pow,mul_pow]
  ring

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z b C : ℝ}
  {i : ℕ} (h : Step hp u y s t d)
include h

theorem Step.F_bound (hz : Size z) (hi : i ≤ 1) (hc : 0 ≤ C)
    (hr : Scale hp y s t d C z i) :
    Bound d (sourceCost p C / (z^2*K z^((i+2)*2))) (F hp y s z) (F hp y t z) := by
  have ha := h.ratio_bound hz
  have hx := Ioo_subset_Ioc_self hz.film
  have hb := hr.square_den hz hc
  have hi' := ha.inv_shift (ratio h.ready h.left hx) (ratio h.ready h.right hx)
  have hq := h.q_bound hz (show (i+2)*2 ≤ 6 by omega)
  apply ((hq.mul hi'.cube).add ((hb.sq.mul hi'.sq).mul ha.shifted)).mono
  have hz' := hz.pos
  have hk := hz.kp
  rw [pow_mul]
  exact (rearrange_cost p C z (K z^(i+2))).le.trans
    (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))

theorem Step.iterate (hb : Zone b) (hi : i ≤ 1) (hc : 0 ≤ C)
    (hr : ∀ z ∈ Ioo 0 b, Scale hp y s t d C z i) :
    Forcing ((i+2)*2) b (sourceCost p C * d) (W hp y s - W hp y t) := by
  refine ⟨((W_mem hp y).1.dom h.left.1).sub ((W_mem hp y).1.dom h.right.1),hb,
    mul_nonneg (sourceCost_pos ..).le h.nn,
    h.graph.trans (le_mul_of_one_le_left h.nn (sourceCost_one ..)),?_⟩
  filter_upwards [dx_ae 0 b,h.formula.filter_mono (ae_mono (dx_le le_rfl hb.right.2))]
    with z hz he
  rw [he,Pi.sub_apply,← div_mul_eq_mul_div]
  exact (h.F_bound (hb.2 _ (Ioo_subset_Ioc_self hz)) hi hc (hr z hz)).diff

theorem Step.four (hb : Zone b) :
    Forcing 4 b (sourceCost p graphConstant * d) (W hp y s - W hp y t) :=
  h.iterate hb (show 0 ≤ 1 by decide) graphConstant_pos.le
    (fun _ hz => h.first ⟨hz.1,hz.2.le.trans hb.right.2⟩)

omit h in
def firstCost (p : Setting) (hb : Zone b) := improveCost hb * sourceCost p graphConstant

omit h in
theorem firstCost_pos (p : Setting) (hb : Zone b) : 0 < firstCost p hb :=
  mul_pos (improveCost_pos hb) (sourceCost_pos ..)

theorem Step.better (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖r hp y s z - r hp y t z‖ ≤ firstCost p hb*z/K z*d := by
  have he := (h.four hb).improve hz
  rw [h.r_sub ⟨hz.1.le,hz.2.le.trans hb.right.2⟩] at he
  exact he.trans_eq (by unfold firstCost; ring)

theorem Step.six (hb : Zone b) :
    Forcing 6 b (sourceCost p (firstCost p hb) * d) (W hp y s - W hp y t) := by
  apply h.iterate hb (show 1 ≤ 1 by decide) (firstCost_pos p hb).le
  intro z hz
  have he {a : ℝ} (ha : Still p u a) : ‖r hp y a z‖ ≤ firstCost p hb*z/K z := by
    have hl := (Step.initial h.ready ha).better hb hz
    rwa [r_zero hp y ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,sub_zero,mul_one] at hl
  rw [Scale,pow_one]
  exact ⟨h.nn,he h.left,he h.right,h.better hb hz⟩

end ThinFilm.Edge
