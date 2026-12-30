module

public import Solution.Physical.Leading

/-! One fixed complex ball for the whole construction. No restriction on
competitors beyond the prescribed E ball is used. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve Airy

variable {p : Setting} (hp : p.Valid)

theorem open_neighborhood : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ x : U p, ‖x‖ < r → Ready hp (history x) (param hp x) ∧ AnalyticAt ℂ (param hp) x := by
  have he := (ready_near hp).and (param_analytic hp).eventually_analyticAt
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min r (1/2),lt_min hr (by norm_num),lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  intro x hx
  exact h (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (lt_min_iff.mp hx).1))

def radius := (open_neighborhood hp).choose

def branch : Branch p where
  radius := radius hp
  bound := Uniqueness.bound hp
  W u := W hp (param hp (control p u))
  q u := q hp (param hp (control p u))
  analyticW := coords hp

theorem radius_pos : 0 < radius hp := (open_neighborhood hp).choose_spec.1
theorem radius_lt : radius hp < 1 := (open_neighborhood hp).choose_spec.2.1

theorem in_ball {x : U p} (hx : ‖x‖ < radius hp) :
    Ready hp (history x) (param hp x) ∧ AnalyticAt ℂ (param hp) x :=
  (open_neighborhood hp).choose_spec.2.2 _ hx

theorem ready {u : Profile} (hu : Small (branch hp) u) :
    Ready hp u (param hp (control p u)) := by
  have he := (in_ball hp (x := control p u) hu.2).1
  rwa [hu.1.history_control hp] at he

theorem physical {u : ℝ → ℝ} (hu : Small (branch hp) (complexify u)) :
    Physical hp u (param hp (control p (complexify u))) :=
  ⟨ready hp hu,hu.2.trans (radius_lt hp)⟩

theorem W_rest {t : ℝ} (ht : t ∈ p.w.times) : EqOn (W hp 0 t) 0 (Icc 0 R) := by
  have he := congrArg Prod.snd (eval_input hp 0 ht)
  rw [zero_image,zero_image] at he
  exact ((W_mem hp 0).1.dom ht).unique InD.zero (he.symm.trans InD.B_zero.symm)

theorem q_rest (t : ℝ) : EqOn (q hp 0 t) 0 (Icc 0 R) := by
  rw [q,zero_image,zero_image,zero_image,neg_zero]
  have he := (solve_in 0).unique InD.zero ((solve_B 0).trans InD.B_zero.symm)
  rwa [solve,zero_image] at he

theorem at_rest {t : ℝ} (ht : t ∈ p.w.times) :
    EqOn ((branch hp).W 0 t) 0 (Icc 0 R) ∧ position 0 t = t ∧
      EqOn (filmH (branch hp) 0 t) H (Icc 0 R) ∧ EqOn (filmQ (branch hp) 0 t) 0 (Icc 0 R) := by
  have hw : EqOn ((branch hp).W 0 t) 0 (Icc 0 R) := by
    change EqOn (W hp (param hp (control p 0)) t) _ _
    rw [Input.control_zero,param_zero]
    exact W_rest hp ht
  have he : EqOn (excess p 0 ((branch hp).W 0) t) 0 (Icc 0 R) := by
    intro z hz
    simp [excess,speedRoot,hw hz]
  have h₀ : complexify 0 = 0 := by ext1; simp [complexify]
  refine ⟨hw,by simp [position],?_,?_⟩
  · intro z hz
    rw [filmH,filmC,h₀,height_at_rest he hz]
    rfl
  intro z hz
  rw [filmQ,h₀]
  change (q hp (param hp (control p 0)) t z).re = 0
  rw [Input.control_zero,param_zero,q_rest hp t hz]
  rfl

end ThinFilm.Implicit
