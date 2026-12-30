module

public import Solution.Lift.Residual

/-! Representatives of weighted classes and bounded pointwise multipliers.
All representatives here are compared on (0,R) with Lebesgue measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

def Represents (x : X) (f : Profile) := (x : Profile) =ᵐ[dx 0 R] f

namespace Represents
variable {x y : X} {f g : Profile}

theorem self (x : X) : Represents x x := EventuallyEq.rfl

theorem of_mem (h : MemLp f 2 weight) : Represents (inX f) f := inX_ae h

theorem mem (h : Represents x f) : MemLp f 2 weight :=
  (Lp.memLp x).ae_eq (h.filter_mono weight_dx.ae_le)

theorem eq (h : Represents x f) : inX f = x :=
  (inX_congr h.mem h.symm).trans (square_repr _)

theorem ext (h : Represents x f) (k : Represents y f) : x = y := h.eq.symm.trans k.eq

theorem congr (h : Represents x f) (he : f =ᵐ[dx 0 R] g) : Represents x g :=
  EventuallyEq.trans h he

theorem add (h : Represents x f) (k : Represents y g) : Represents (x+y) (f+g) :=
  ((Lp.coeFn_add x y).filter_mono dx_weight.ae_le).trans (EventuallyEq.add h k)

theorem sub (h : Represents x f) (k : Represents y g) : Represents (x-y) (f-g) :=
  ((Lp.coeFn_sub x y).filter_mono dx_weight.ae_le).trans (EventuallyEq.sub h k)

theorem smul (h : Represents x f) (a : ℂ) : Represents (a • x) (a • f) :=
  ((Lp.coeFn_smul a x).filter_mono dx_weight.ae_le).trans
    (EventuallyEq.smul (EventuallyEq.refl _ (fun _ => a)) h)

theorem zero : Represents 0 0 := (Lp.coeFn_zero ℂ 2 weight).filter_mono dx_weight.ae_le

end Represents

namespace Lift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Multiplier (m : E → Profile) : Prop where
  cts : ∀ y, ContinuousOn (m y) (Ioc 0 R)
  add : ∀ y y' z, z ∈ Ioc 0 R → m (y+y') z = m y z + m y' z
  smul : ∀ (a : ℂ) y z, z ∈ Ioc 0 R → m (a • y) z = a * m y z
  bound : ∃ C : ℝ, 0 < C ∧ ∀ y z, z ∈ Ioc 0 R → ‖m y z‖ ≤ C * ‖y‖

namespace Multiplier
variable {m : E → Profile} (h : Multiplier m)
include h

theorem bnd (y : E) : ∀ᵐ z ∂weight, ‖m y z‖ ≤ h.bound.choose * ‖y‖ :=
  weight_ae.mono fun z hz => h.bound.choose_spec.2 y z (Ioo_subset_Ioc_self hz)

theorem lp (y : E) : MemLp (m y) ∞ weight :=
  memLp_top_of_bound ((((h.cts y).mono Ioo_subset_Ioc_self).aestronglyMeasurable
    measurableSet_Ioo).mono_ac weight_dx) _ (h.bnd y)

theorem rep (y : E) (x : X) : Represents (inX ((x : Profile)*m y)) ((x : Profile)*m y) :=
  Represents.of_mem ((Lp.memLp x).mul (h.lp y))

def act : E →L[ℂ] X →L[ℂ] X :=
  (LinearMap.mk₂ ℂ (fun (y : E) (x : X) => inX ((x : Profile)*m y))
    (by
      intro a b x
      refine ((h.rep (a+b) x).congr ?_).ext ((h.rep a x).add (h.rep b x))
      filter_upwards [dx_ae 0 R] with z hz
      simp only [Pi.mul_apply, Pi.add_apply,h.add _ _ _ (Ioo_subset_Ioc_self hz),mul_add])
    (by
      intro a b x
      refine ((h.rep (a • b) x).congr ?_).ext ((h.rep b x).smul a)
      filter_upwards [dx_ae 0 R] with z hz
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul,h.smul _ _ _ (Ioo_subset_Ioc_self hz)]
      ring)
    (by
      intro a x y
      refine ((h.rep a (x+y)).congr ?_).ext ((h.rep a x).add (h.rep a y))
      filter_upwards [(Lp.coeFn_add x y).filter_mono dx_weight.ae_le] with z hz
      simp only [Pi.mul_apply,hz, Pi.add_apply,add_mul])
    (by
      intro a b x
      refine ((h.rep b (a • x)).congr ?_).ext ((h.rep b x).smul a)
      filter_upwards [(Lp.coeFn_smul a x).filter_mono dx_weight.ae_le] with z hz
      simp only [Pi.mul_apply,hz, Pi.smul_apply, smul_eq_mul,mul_assoc])).mkContinuous₂
    h.bound.choose (by
      intro y x
      have hi := square_mul_bound (Lp.memLp x) (h.lp y)
        (mul_nonneg h.bound.choose_spec.1.le (norm_nonneg _)) (h.bnd y)
      rw [square_repr] at hi
      exact hi)

theorem action (y : E) {x : X} {f : Profile} (hx : Represents x f) :
    Represents (h.act y x) (f*m y) :=
  (h.rep y x).congr (EventuallyEq.mul hx EventuallyEq.rfl)

end Multiplier
end Lift
end ThinFilm
