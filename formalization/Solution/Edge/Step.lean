module

public import Solution.Edge.Pairs

/-! Observations and the initial state all have instantaneous speed one.
The initial state gives a zero comparison for the pointwise bound. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy Modes Implicit

theorem InV.slope_sub {x y : Profile} (hx : InV x) (hy : InV y) :
    EqOn (dz 1 (x-y)) (dz 1 x - dz 1 y) (Icc 0 R) := by
  intro z hz
  rw [show x-y = x+(-1:ℂ) • y by simp [sub_eq_add_neg],
    hx.slope_add (hy.smul _) hz,Pi.add_apply,hy.slope_smul _ hz]
  simp [sub_eq_add_neg]

theorem InV.inV_sub {x y : Profile} (hx : InV x) (hy : InV y) :
    inV (x-y) = inV x - inV y := by
  rw [show x-y = x+(-1:ℂ) • y by simp [sub_eq_add_neg],
    hx.inV_add (hy.smul _),hy.inV_smul,neg_one_smul ℂ (inV y)]
  simp [sub_eq_add_neg]

namespace Edge

def Still (p : Setting) (u : Profile) (t : ℝ) := t ∈ p.w.times ∧ u t = 0

structure Step {p : Setting} (hp : p.Valid) (u : Profile) (y : Param hp) (s t d : ℝ) : Prop where
  ready : Ready hp u y
  left : Still p u s
  right : Still p u t
  nn : 0 ≤ d
  graph : ‖B (W hp y s - W hp y t)‖ ≤ d
  flux : ‖second (q hp y s - q hp y t)‖ ≤ ‖mass p‖*d

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z : ℝ}

theorem Still.of_obs (h : Ready hp u y) (ht : t ∈ p.w.observe) : Still p u t :=
  ⟨hp.1.tail ht,h.data.tail hp ht⟩

theorem Still.root (ht : Still p u t) : speedRoot u t = 1 := by simp [speedRoot,ht.2]

theorem Still.height (ht : Still p u t) (hp : p.Valid) (y : Param hp) :
    Ht hp u y t = wave + dz 1 (W hp y t) := by
  have he : excess p u (W hp y) t = W hp y t := by
    ext1 z
    simp [excess,ht.root]
  ext1 z
  rw [Ht,ThinFilm.height,he]
  rfl

theorem Step.obs (h : Ready hp u y) (hs : s ∈ p.w.observe) (ht : t ∈ p.w.observe) :
    Step hp u y s t (|s-t|^p.α) := by
  have hl := hp.1.tail hs
  have hr := hp.1.tail ht
  refine ⟨h,.of_obs h hs,.of_obs h ht,by positivity,?_,?_⟩
  · rw [((W_mem hp y).1.dom hl).B_sub ((W_mem hp y).1.dom hr)]
    exact h.B_diff hl hr
  rw [← ((q_in hp y s).sub (q_in hp y t)).norm,(q_in hp y s).inV_sub (q_in hp y t)]
  exact h.q_diff hl hr

theorem Step.initial (h : Ready hp u y) (hs : Still p u s) : Step hp u y s 0 1 := by
  refine ⟨h,hs,⟨hp.initial,h.data.vanishes hp.start⟩,zero_le_one,?_,?_⟩
  · rw [((W_mem hp y).1.dom hs.1).B_sub ((W_mem hp y).1.dom hp.initial),
      show B (W hp y 0) = 0 from ((W_mem hp y).initial hp).2.1,sub_zero]
    exact h.B_bound hs.1
  rw [← ((q_in hp y s).sub (q_in hp y 0)).norm,(q_in hp y s).inV_sub (q_in hp y 0),
    q_coord hp y 0,tangent_zero,zero_image,neg_zero,sub_zero,mul_one,(q_in hp y s).norm]
  exact h.q_bound hs.1

def r (hp : p.Valid) (y : Param hp) (t z : ℝ) := dz 1 (W hp y t) z

theorem r_zero (hp : p.Valid) (y : Param hp) (hz : z ∈ Icc 0 R) : r hp y 0 z = 0 := by
  rw [r,dz_congr 1 (W_zero hp y) hz]
  simp [dz]

theorem Step.r_sub (h : Step hp u y s t d) (hz : z ∈ Icc 0 R) :
    dz 1 (W hp y s - W hp y t) z = r hp y s z - r hp y t z :=
  ((W_mem hp y).1.dom h.left.1).1.slope_sub ((W_mem hp y).1.dom h.right.1).1 hz

end Edge
end ThinFilm
