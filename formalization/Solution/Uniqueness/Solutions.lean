module

public import Solution.Uniqueness.Compare

/-! Full-interval uniqueness and continuation from equality of the
physical heights, including controls that differ before T. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace ThinFilm
open Curve

variable {p : Setting} {u v : Profile} {W Z : Field} {t : ℝ}

theorem Input.root_tail (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) :
    speedRoot u t = 1 := by simp [speedRoot,hu.tail hp ht]

theorem Input.root_tail_d (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) :
    derivWithin (speedRoot u) p.w.times t = 0 := by
  have h : speedRoot u =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem (hp.after ht)] with s hs
    simp [speedRoot,hu.vanishes hs]
  rw [← iteratedDerivWithin_one,
    (h.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq h.eq_of_nhds]
  simp

theorem Input.no_lift (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) (W : Field) :
    excess p u W t = W t := by
  ext1 z
  simp [excess,hu.root_tail hp ht]

theorem Input.tail_height (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) (W : Field) :
    height p u W t = Modes.wave + dz 1 (W t) := by
  ext1 z
  rw [height,hu.no_lift hp ht]
  rfl

theorem InV.by_slope {y w : Profile} (hy : InV y) (hw : InV w)
    (he : EqOn (dz 1 y) (dz 1 w) (Icc 0 R)) : EqOn y w (Icc 0 R) := by
  intro z hz
  rw [hy.link₀.value Airy.length_pos.le hz,hw.link₀.value Airy.length_pos.le hz,
    hy.2.1,hw.2.1,primitive_congr
      ((dx_ae 0 R).mono fun _ hx => he (Ioo_subset_Icc_self hx)) hz]

namespace Uniqueness
variable (hp : p.Valid)

theorem paired (b : Part p) (a : Curve (clock hp b) ℂ)
    (hw : Solves p u W) (hz : Solves p v Z)
    (h : ∀ t ∈ (clock hp b).J, speedRoot u (b.start+t) - 1 = ev t a ∧
      speedRoot v (b.start+t) - 1 = ev t a ∧ derivWithin (speedRoot u) p.w.times (b.start+t) =
      derivWithin (speedRoot v) p.w.times (b.start+t)) : same hp b a W Z := by
  intro t ht
  have hi := part_map hp b ht
  obtain ⟨hu,hv,hd⟩ := h t ht
  have h₁ := (Lift.equation hp _ _ hw.1 hw.2.1).mp hw _ hi
  have h₂ := (Lift.equation hp _ _ hz.1 hz.2.1).mp hz _ hi
  rw [hu,hd] at h₁
  rw [hv] at h₂
  linear_combination (norm := abel) h₁ - h₂

theorem unique (hw : Solves p u W) (hz : Solves p u Z)
    (a : PathSpace hp ℂ) (he : ∀ t ∈ p.w.times, speedRoot u t = 1 + ev t a)
    (ha : ‖a‖ < radius hp (whole hp)) (hb : eNorm p W < bound hp)
    (hc : eNorm p Z < bound hp) : ∀ t ∈ p.w.times, EqOn (W t) (Z t) (Icc 0 R) := by
  have hx := part_bound hp (whole hp) (data a).1
  let v := Curve.mk (clock hp (whole hp)) _ hx.1
  have hv : ‖v‖ < radius hp (whole hp) :=
    hx.2.trans_lt ((congrArg Norm.norm (data a).2).trans_lt ha)
  have h : same hp (whole hp) v W Z := by
    apply paired hp _ v hw hz
    intro t ht
    rw [eval_mk hx.1 ht,he _ (part_map hp (whole hp) ht),add_sub_cancel_left]
    exact ⟨rfl,rfl,rfl⟩
  exact compare hp _ hw.1 hz.1 v hv (lt_min_iff.mp hb).1 (lt_min_iff.mp hc).1
    (hw.2.1.trans hz.2.1.symm) h

theorem continuation (hu : Input p u) (hv : Input p v)
    (hw : Solves p u W) (hz : Solves p v Z) (hb : eNorm p W < bound hp)
    (hc : eNorm p Z < bound hp)
    (he : EqOn (height p u W p.w.T) (height p v Z p.w.T) (Icc 0 R)) :
    ∀ t ∈ p.w.observe, EqOn (height p u W t) (height p v Z t) (Icc 0 R) := by
  have ht : p.w.T ∈ p.w.observe := left_mem_Icc.mpr hp.1.2.2.2.2.le
  rw [hu.tail_height hp ht,hv.tail_height hp ht] at he
  have hi := hp.1.tail ht
  have hi' := (hw.1.dom hi).1.by_slope (hz.1.dom hi).1
    (fun _ hx => add_left_cancel (he hx))
  have h : same hp (tail hp) 0 W Z := by
    apply paired hp _ _ hw hz
    intro s hs
    have hobs : (tail hp).start+s ∈ p.w.observe :=
      ⟨le_add_of_nonneg_right hs.1,(part_map hp _ hs).2⟩
    rw [hu.root_tail hp hobs,hv.root_tail hp hobs,hu.root_tail_d hp hobs,
      hv.root_tail_d hp hobs,Implicit.zero_image,sub_self]
    exact ⟨rfl,rfl,rfl⟩
  have hk := compare hp (tail hp) hw.1 hz.1 0
    (by rw [norm_zero]; exact radius_pos ..) (lt_min_iff.mp hb).2 (lt_min_iff.mp hc).2 hi' h
  intro t hs
  rw [hu.tail_height hp hs,hv.tail_height hp hs]
  exact fun _ hx => congrArg (_ + ·) (dz_congr 1 (hk t hs) hx)

end Uniqueness
end ThinFilm
