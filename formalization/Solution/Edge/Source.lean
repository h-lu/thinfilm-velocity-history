module

public import Solution.Edge.Step

/-! The source of the third-order equation for h−H in §4. We extract
the weighted representative from the already proved nonlinear flux identity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

def expression (a b Q : ℂ) :=
  Q * ((1+a)⁻¹)^3 + b^2 * ((1+a)⁻¹)^2 * (3+2*a)

theorem rearrange {H r Q B : ℂ} (hH : H ≠ 0) (hn : 1+r/H ≠ 0)
    (he : Q = (1+r/H)^3*B-H*(r/H)^2*(1+r/H)*(3+2*(r/H))) :
    B/H^3 = expression (r/H) (r/H^2) (Q/H^3) := by
  rw [expression,he,show r/H^2 = r/H/H by ring]
  generalize r/H = a at *
  field_simp
  ring

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z : ℝ}

def F (hp : p.Valid) (y : Param hp) (t z : ℝ) : ℂ :=
  expression (r hp y t z/wave z) (r hp y t z/wave z^2) (q hp y t z/wave z^3)

theorem ratio (h : Ready hp u y) (ht : Still p u t) (hz : z ∈ Ioc 0 R) :
    ‖r hp y t z/wave z‖ ≤ 1/2 := by
  have he := h.close t ht.1 z hz
  rw [ht.height hp y,Pi.add_apply,show (H z : ℂ) = wave z by rfl,add_div,
    div_self (Lift.wave_ne hz),add_sub_cancel_left] at he
  exact he

theorem formula (h : Ready hp u y) (ht : Still p u t) :
    source (W hp y t) =ᵐ[dx 0 R] F hp y t := by
  have hw := (W_mem hp y).1.dom ht.1
  have he := Lift.total_rep hp (0,B (W hp y t)) (Represents.self _)
  have hh := Lift.flux_rep hp (W := W hp y) u hw
  rw [ht.root,sub_self] at hh
  have hq := (h.toFits.q_ae ht.1).trans (EventuallyEq.trans (EventuallyEq.symm hh) he)
  filter_upwards [hq,dx_ae _ _] with x hx hz
  have hx' := Ioo_subset_Ioc_self hz
  have hn := Lift.wave_ne hx'
  have hl : 1+r hp y t x/wave x ≠ 0 := by
    rw [← div_self hn,← add_div]
    have hne := h.nonzero ht.1 hx'
    rw [ht.height hp y] at hne
    exact div_ne_zero hne hn
  apply rearrange hn hl
  simpa only [r,Lift.scale,Lift.mult,Lift.ratio,Lift.numerator,zero_mul,zero_add,add_zero,
    mul_one,dz_congr 1 hw.solve_eq (Ioo_subset_Icc_self hz)] using hx

theorem Step.formula (h : Step hp u y s t d) :
    source (W hp y s - W hp y t) =ᵐ[dx 0 R] F hp y s - F hp y t := by
  have he := ((W_mem hp y).1.dom h.left.1).B_sub ((W_mem hp y).1.dom h.right.1)
  have hl := (Represents.self (B (W hp y s))).sub (Represents.self (B (W hp y t)))
  rw [← he] at hl
  filter_upwards [show ∀ᵐ x ∂dx 0 R, _ from hl,
    Edge.formula h.ready h.left,Edge.formula h.ready h.right] with z hz hs ht
  rw [Pi.sub_apply,← hs,← ht,Modes.source,Modes.source,Modes.source,hz,Pi.sub_apply,sub_div]

end ThinFilm.Edge
