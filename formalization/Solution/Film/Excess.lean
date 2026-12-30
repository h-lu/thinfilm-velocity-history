module

public import Solution.Uniqueness.Solutions

/-! Recover Y and −∂ₜY as V-valued paths before using any pointwise
fourth derivative. The primitive identity enforces both mass constraints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve ContinuousLinearMap Airy

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {t z : ℝ}

def mass (p : Setting) : Lift.Data →L[ℂ] V :=
  (fst ℂ ℂ X).smulRight (inV (liftP p)) + weakInverse.comp (snd ℂ ℂ X)

def q (hp : p.Valid) (y : Param hp) (t : ℝ) :=
  profileV (-mass p (ev t (tangent hp y)))

theorem q_in (hp : p.Valid) (y : Param hp) (t : ℝ) : InV (q hp y t) := profileV_in _

theorem q_coord (hp : p.Valid) (y : Param hp) (t : ℝ) :
    inV (q hp y t) = -mass p (ev t (tangent hp y)) := inV_profileV _

theorem q_V (hp : p.Valid) (y : Param hp) :
    HolderPath 0 p.α p.w.times (fun t => inV (q hp y t)) := by
  simp only [q_coord]
  exact ((data (tangent hp y)).1.postC hp.ud (-mass p)).1

theorem q_holder (hp : p.Valid) (y : Param hp) :
    HolderPath 0 p.α p.w.times (fun t => second (q hp y t)) := by
  have h := ((q_V hp y).postC hp.ud V.subtypeL).1
  exact h.congr fun t _ => (q_in hp y t).val

namespace Fits
variable (h : Fits hp u y)
include h

theorem Y_eq (ht : t ∈ p.w.times) :
    excess p u (W hp y) t = Lift.Y p (ev t (base hp y)) (W hp y t) := by
  ext1 z
  simp only [excess,h.root ht,add_sub_cancel_left,Lift.Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem ht_eq (ht : t ∈ p.w.times) :
    height p u (W hp y) t = Lift.ht p (ev t (base hp y)) (W hp y t) := by
  ext1 z
  rw [height,h.Y_eq ht]
  rfl

theorem Y_mem (ht : t ∈ p.w.times) : InV (excess p u (W hp y) t) := by
  rw [h.Y_eq ht]
  exact Lift.Y_mem hp _ ((W_mem hp y).1.dom ht)

theorem Y_coord (ht : t ∈ p.w.times) :
    inV (excess p u (W hp y) t) = mass p (ev t (input hp y)) := by
  have hw := (W_mem hp y).1.dom ht
  rw [h.Y_eq ht,Lift.Y,((Lift.admissible hp).smul _).inV_add hw.1,
    (Lift.admissible hp).inV_smul, hw.coord,eval_input hp y ht]
  rfl

theorem Y_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (fun s => inV (excess p u (W hp y) s)) (-inV (q hp y t)) p.w.times t := by
  rw [q_coord,neg_neg]
  exact (clm_dw (mass p) (input_d hp y ht)).congr (fun _ hs => h.Y_coord hs) (h.Y_coord ht)

theorem height_d (ht : t ∈ p.w.times) (hz : z ∈ Icc 0 R) :
    HasDerivWithinAt (fun s => height p u (W hp y) s z) (-dz 1 (q hp y t) z) p.w.times t := by
  have hh := clm_dw (slopeV z hz) (h.Y_d ht)
  rw [map_neg,(q_in hp y t).eval_slope hz] at hh
  exact (hh.const_add (H z : ℂ)).congr
    (fun _ hs => congrArg (_ + ·) ((h.Y_mem hs).eval_slope hz).symm)
    (congrArg (_ + ·) ((h.Y_mem ht).eval_slope hz).symm)

omit h in
theorem Y_right (ht : t ∈ p.w.times) : dz 2 (excess p u (W hp y) t) R = 0 := by
  have he : excess p u (W hp y) t =ᶠ[𝓝[Icc 0 R] R] W hp y t := by
    filter_upwards [Lift.right hp] with x hx
    simp [excess,hx]
  rw [dz,he.iteratedDerivWithin_eq (he.eq_of_nhdsWithin (right_mem_Icc.mpr length_pos.le))]
  exact ((W_mem hp y).1.dom ht).2.2.1

theorem Y_start : EqOn (excess p u (W hp y) 0) 0 (Icc 0 R) := by
  rw [h.Y_eq hp.initial,Lift.Y,base_zero,zero_smul,zero_add]
  exact W_zero hp y

theorem excess_law : ExcessLaw p u (W hp y) (q hp y) := by
  refine ⟨h.Y_start,fun t ht => ⟨h.Y_mem ht,Y_right (y := y) (u := u) ht,fun z hz => ⟨?_,?_⟩⟩⟩
  · simp only [height,add_sub_cancel_left]
    exact (h.Y_mem ht).value hz
  have hd := clm_dw (valueV z hz) (h.Y_d ht)
  rw [map_neg,(q_in hp y t).eval_value hz] at hd
  exact hd.congr (fun _ hs => ((h.Y_mem hs).eval_value hz).symm)
    ((h.Y_mem ht).eval_value hz).symm

end Fits
end ThinFilm.Implicit
