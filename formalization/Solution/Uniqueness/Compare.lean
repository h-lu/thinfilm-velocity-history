module

public import Solution.Uniqueness.Interval

/-! Comparison in a fixed neighborhood of E. One radius works at
initial time and on the delayed observation interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace ThinFilm.Uniqueness
open Curve
variable {p : Setting} {W Z : Field} {t : ℝ} (hp : p.Valid) (b : Part p)

theorem absorbs :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : Curve (clock hp b) ℂ) (x y : Curve (clock hp b) X),
      ‖a‖ < r → ‖x‖ < r → ‖y‖ < r →
      ‖x-y‖ ≤ cost (clock hp b) * ‖nr hp b a y - nr hp b a x‖ → x = y := by
  have h := absorption (Curve.join (F := ℂ) (G := X) (clock hp b))
    ((Lift.poly hp).lift (clock hp b)) (positive (c := clock hp b) rfl)
  unfold nr
  exact h

def radius := (absorbs hp b).choose
theorem radius_pos : 0 < radius hp b := (absorbs hp b).choose_spec.1

def small := radius hp b / (fullTime hp).cost
theorem small_pos : 0 < small hp b := div_pos (radius_pos hp b) (fullTime hp).cost_pos

def bound := min (small hp (whole hp)) (small hp (tail hp))
theorem bound_pos : 0 < bound hp := lt_min (small_pos hp _) (small_pos hp _)

def same (a : Curve (clock hp b) ℂ) (W Z : Field) :=
  ∀ t ∈ (clock hp b).J, parabolic p W (b.start+t) +
      (Lift.poly hp).rem (ev t a,B (W (b.start+t))) = parabolic p Z (b.start+t) +
      (Lift.poly hp).rem (ev t a,B (Z (b.start+t)))

theorem compare (hw : InE p W) (hz : InE p Z) (a : Curve (clock hp b) ℂ)
    (ha : ‖a‖ < radius hp b) (hw' : eNorm p W < small hp b) (hz' : eNorm p Z < small hp b)
    (h₀ : EqOn (W b.start) (Z b.start) (Icc 0 R)) (he : same hp b a W Z) :
    ∀ t ∈ Icc b.start p.w.τ, EqOn (W t) (Z t) (Icc 0 R) := by
  let x := state hp b hw
  let y := state hp b hz
  let g := nr hp b a y - nr hp b a x
  have hi := initial hp b
  have h : B (W (b.start+0)) = B (Z (b.start+0)) := by
    rw [add_zero]
    exact (hw.dom ⟨b.mem.1,b.mem.2.le⟩).B_congr h₀
  have h0 : ev 0 g = 0 := by
    unfold g
    rw [map_sub, nr_eval hp b _ hz hi, nr_eval hp b _ hw hi,h,sub_self]
  have hd : Schauder.Equation (clock hp b).hi (path g) (path (x-y)) := by
    refine ⟨?_,fun s hs => ?_⟩
    · rw [path,map_sub,eval_state hp b hw hi,eval_state hp b hz hi,h,sub_self]
    have h' := he s hs
    unfold parabolic at h'
    simp only [path,g,map_sub]
    apply ((state_d hp b hw hs).sub (state_d hp b hz hs)).congr_deriv
    rw [nr_eval hp b a hz hs,nr_eval hp b a hw hs,eval_state hp b hw hs,eval_state hp b hz hs]
    linear_combination (norm := abel) h'
  have hx : ‖x‖ < radius hp b := (state_norm hp b hw).trans_lt
    ((lt_div_iff₀' (fullTime hp).cost_pos).mp hw')
  have hy : ‖y‖ < radius hp b := (state_norm hp b hz).trans_lt
    ((lt_div_iff₀' (fullTime hp).cost_pos).mp hz')
  have hxy := (absorbs hp b).choose_spec.2 a x y ha hx hy (estimate rfl h0 hd)
  intro t ht
  have ht' : t ∈ p.w.times := ⟨b.mem.1.trans ht.1,ht.2⟩
  apply (hw.dom ht').unique (hz.dom ht')
  have hk : ev (t-b.start) x = ev (t-b.start) y := congrArg _ hxy
  rw [eval_state hp b hw (part_mem hp b ht), eval_state hp b hz (part_mem hp b ht),
    add_sub_cancel] at hk
  exact hk

end ThinFilm.Uniqueness
