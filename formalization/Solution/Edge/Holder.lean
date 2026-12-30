module

public import Solution.Edge.Cubic

/-! Pass the paired estimates to the exact Hölder coordinates of
the observation interval. Both endpoints are included. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z b C : ℝ}

theorem time_bound (h : Ready hp u y) {f : Profile} (h₀ : f 0 = 0)
    (he : ∀ s t d, Step hp u y s t d → ‖f s - f t‖ ≤ C*d) :
    HolderPath 0 p.α p.w.observe f ∧ ‖jet 0 p.α p.w.observe f‖ ≤ C := by
  have hl (t : ℝ) (ht : t ∈ p.w.observe) : ‖f t‖ ≤ C := by
    have hd := he _ _ _ (Step.initial h (.of_obs h ht))
    rwa [h₀,sub_zero,mul_one] at hd
  exact Curve.bounds (obsTime hp)
    ((norm_nonneg _).trans (hl _ (left_mem_Icc.mpr hp.1.2.2.2.2.le)))
    hl fun _ hs _ ht => he _ _ _ (Step.obs h hs ht)

theorem theta_bound (h : Ready hp u y) (hb : Zone b) :
    HolderPath 0 p.α p.w.observe (theta hp b y) ∧
    ‖jet 0 p.α p.w.observe (theta hp b y)‖ ≤ c₂ hb * cost p hb := by
  apply time_bound h (theta_zero h hb)
  intro s t d hd
  rw [← hd.theta_diff hb,mul_assoc]
  exact (hd.six hb).intercept_bound

def Q (hp : p.Valid) (y : Param hp) (z t : ℝ) := cubic z (r hp y t z)
def S (hp : p.Valid) (y : Param hp) (z t : ℝ) := scaled (W hp y t) z

theorem Q_eq (hp : p.Valid) (hu : Small (branch hp) u) (z : ℝ) :
    EqOn (quotient (branch hp) u z) (Q hp (param hp (control p u)) z) p.w.observe := by
  intro t ht
  have he := (Still.of_obs (ready hp hu) ht).height hp (param hp (control p u))
  unfold quotient
  change (Ht hp u _ t z ^ 3 - _) / _ = _
  rw [he,Pi.add_apply]
  rfl

theorem Q_holder (h : Ready hp u y) (hz : z ∈ Ioc 0 R) :
    HolderPath 0 p.α p.w.observe (Q hp y z) := by
  let C := (4 * (‖wave z‖ + graphConstant*z)^3 + ‖-(wave z^3)‖)/‖(3:ℂ)*z^3‖
  apply (time_bound h (f := Q hp y z) (C := C) ?_ ?_).1
  · rw [Q,r_zero hp y (Ioc_subset_Icc_self hz)]
    simp [cubic]
  intro s t d hd
  have hr := hd.first hz
  rw [Scale,pow_zero,div_one] at hr
  have he := ((((Bound.const hd.nn (wave z)).add hr).cube.add
    (Bound.const hd.nn (-(wave z^3)))).divide ((3:ℂ)*z^3)).diff
  simp only [Q,cubic,sub_eq_add_neg,C] at he ⊢
  exact he

theorem jet_distance (hp : p.Valid) {f g : Profile}
    (hg : HolderPath 0 p.α p.w.observe g)
    (he : HolderPath 0 p.α p.w.observe (f-g) ∧ ‖jet 0 p.α p.w.observe (f-g)‖ ≤ C) :
    dist (jet 0 p.α p.w.observe g) (jet 0 p.α p.w.observe f) ≤ C := by
  have hh := he.1.jet_add hg (obsTime hp).ud
  rw [sub_add_cancel] at hh
  rw [dist_comm,dist_eq_norm,hh,add_sub_cancel_right]
  exact he.2

theorem Q_dist (h : Ready hp u y) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    dist (jet 0 p.α p.w.observe (theta hp b y)) (jet 0 p.α p.w.observe (Q hp y z)) ≤
      errorCost p hb z := by
  apply jet_distance hp (theta_bound h hb).1
  apply time_bound h
  · rw [Pi.sub_apply,Q,r_zero hp y ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,theta_zero h hb]
    simp [cubic]
  exact fun _ _ _ hd => hd.error_diff hb hz

theorem S_dist (h : Ready hp u y) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    dist (jet 0 p.α p.w.observe (theta hp b y)) (jet 0 p.α p.w.observe (S hp y z)) ≤
      modulus hb z * cost p hb := by
  apply jet_distance hp (theta_bound h hb).1
  apply time_bound h
  · rw [Pi.sub_apply,S,scaled_eq,show dz 1 (W hp y 0) z = 0 from
      r_zero hp y ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,theta_zero h hb,mul_zero,sub_zero]
  exact fun _ _ _ hd => hd.linear_rate hb hz

end ThinFilm.Edge
