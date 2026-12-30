module

public import Solution.Implicit.Branch

/-! The scalar equation yields exactly the prescribed velocity.
The inverse is the principal root, with no branch choice left over. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve

theorem root_germ : ∀ᶠ z in 𝓝 (0:ℂ), ((1+z)^3)^(1/3:ℂ) = 1+z := by
  have h : Tendsto (fun z : ℂ => 1+z) (𝓝 0) (𝓝 1) := by
    simpa using ((show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).const_add 1)
  have k : Tendsto (fun z : ℂ => ((1+z)^3)^(1/3:ℂ)) (𝓝 0) (𝓝 1) := by
    simpa using (h.pow 3).cpow (tendsto_const_nhds (x := (1/3:ℂ))) (by simp)
  have ht := ((k.pow 2).add (k.mul h)).add (h.pow 2)
  have hn := ht.eventually_ne (show (1:ℂ)^2+1*1+1^2 ≠ 0 by norm_num)
  filter_upwards [hn] with z hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right hz
  rw [show ∀ x y : ℂ, (x-y)*(x^2+x*y+y^2) = x^3-y^3 by intros; ring]
  simp [one_div]

theorem root_radius : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → ((1+z)^3)^(1/3:ℂ) = 1+z := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp root_germ
  exact ⟨δ,hδ,fun _ hz => h (by rwa [Metric.mem_ball,dist_zero_right])⟩

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {t : ℝ}

structure Fits (hp : p.Valid) (u : Profile) (y : Param hp) : Prop where
  data : Input p u
  solve : chart hp y = drive hp (control p u)
  small : ‖base hp y‖ < root_radius.choose

theorem fits_near (hp : p.Valid) :
    ∀ᶠ x in 𝓝 (0 : U p), Fits hp (history x) (param hp x) := by
  have h := ((base hp).continuous.tendsto _).comp (param_limit hp)
  rw [zero_image] at h
  filter_upwards [param_law hp,h.norm.eventually (gt_mem_nhds
    (show ‖(0 : PathSpace hp ℂ)‖ < root_radius.choose by
      rw [norm_zero]; exact root_radius.choose_spec.1))] with x he hx
  obtain ⟨hu,hx'⟩ := history_data hp x
  exact ⟨hu,by rw [hx',he],hx⟩

namespace Fits
variable (h : Fits hp u y)
include h

theorem first (ht : t ∈ p.w.times) :
    ev t y.1 + ev t (rootError hp y) = iteratedDerivWithin 2 u p.w.times t / 3 := by
  rw [← drive_fst hp h.data ht,← h.solve]
  exact (map_add (ev t) _ _).symm

theorem zero₁ : ev 0 y.1 = 0 := by
  have he := h.first hp.initial
  rw [root_eq hp _ hp.initial,h.data.flat hp.start,base_zero,rate_zero,acc_zero] at he
  simpa using he

theorem acc_eq (ht : t ∈ p.w.times) : ev t (acc hp y) = ev t y.1 := by
  change ev t (anchor (fullTime hp) y.1) = _
  rw [eval_anchor _ ht]
  exact sub_eq_self.mpr h.zero₁

theorem cube_second (ht : t ∈ p.w.times) :
    HasDerivWithinAt (fun s => 3 * (1 + ev s (base hp y)) ^ 2 * ev s (rate hp y))
      (iteratedDerivWithin 2 u p.w.times t) p.w.times t := by
  have he := h.first ht
  rw [root_eq hp y ht,← h.acc_eq ht] at he
  apply ((((base_d hp y ht).const_add 1).pow 2).const_mul 3 |>.mul (rate_d hp y ht)).congr_deriv
  simp only [path,Pi.pow_apply]
  norm_num
  linear_combination 3 * he

theorem cube_first : EqOn (fun s => 3 * (1 + ev s (base hp y)) ^ 2 * ev s (rate hp y))
    (derivWithin u p.w.times) p.w.times := by
  apply (fullTime hp).match_values (d := iteratedDerivWithin 2 u p.w.times) _
    (fun _ ht => h.cube_second ht) (fun _ ht => h.data.accel hp ht)
  rw [show (fullTime hp).lo = 0 from rfl,rate_zero,mul_zero,h.data.initial_deriv hp]

theorem cube : EqOn (fun s => (1+ev s (base hp y)) ^ 3) (fun s => 1+u s) p.w.times := by
  apply (fullTime hp).match_values (d := derivWithin u p.w.times) _
    _ (fun _ ht => (h.data.1.has (by decide) ht).const_add 1)
  · rw [show (fullTime hp).lo = 0 from rfl,base_zero,h.data.vanishes hp.start,add_zero,one_pow]
  · intro t ht
    apply (((base_d hp y ht).const_add 1).pow 3).congr_deriv
    rw [← h.cube_first ht]
    norm_num [path]

theorem root (ht : t ∈ p.w.times) : speedRoot u t = 1+ev t (base hp y) := by
  have hc : (1+ev t (base hp y)) ^ 3 = 1+u t := h.cube ht
  rw [speedRoot,← hc]
  exact root_radius.choose_spec.2 _ ((Curve.sup _ ht).trans_lt h.small)

theorem root_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (speedRoot u) (ev t (rate hp y)) p.w.times t :=
  ((base_d hp y ht).const_add 1).congr (fun _ hs => h.root hs) (h.root ht)

theorem root_reg : ContDiffOn ℝ 2 (speedRoot u) p.w.times := by
  have h' : ContDiffOn ℝ 2 (path (base hp y)) p.w.times := (accum₂ hp (acc hp y)).1
  exact (contDiffOn_const.add h').congr fun _ ht => h.root ht

end Fits
end ThinFilm.Implicit
