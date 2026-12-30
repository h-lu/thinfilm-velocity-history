module

public import Solution.Implicit.Parameters
public import Solution.Implicit.Calculus

/-! The nonlinear change of coordinates. The first error term is
((1+a)³)''/3 − a'', the second is the time derivative of the actual
nonlinear remainder from the flux identity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve ContinuousLinearMap

variable {p : Setting} (hp : p.Valid) {t : ℝ}

def product := bilin (fullTime hp) (ContinuousLinearMap.mul ℂ ℂ)

def rootError (y : Param hp) :=
  product hp (base hp y) ((2:ℂ) • acc hp y + product hp (base hp y) (acc hp y)) +
  product hp (rate hp y) ((2:ℂ) • (rate hp y + product hp (base hp y) (rate hp y)))

def N := ((Lift.poly hp).lift (fullTime hp)).rem

def fluxError (y : Param hp) := fderiv ℂ (N hp) (input hp y) (tangent hp y)

def chart (y : Param hp) : Param hp := y + (rootError hp y,fluxError hp y)

theorem prod_eq (x y : PathSpace hp ℂ) (ht : t ∈ p.w.times) :
    ev t (product hp x y) = ev t x * ev t y := eval_bilin _ _ _ ht

theorem root_eq (y : Param hp) (ht : t ∈ p.w.times) :
    ev t (rootError hp y) =
    ((1+ev t (base hp y))^2-1) * ev t (acc hp y) +
      2*(1+ev t (base hp y))*(ev t (rate hp y))^2 := by
  simp only [rootError,map_add,map_smul,prod_eq hp _ _ ht,smul_eq_mul]
  ring

theorem N_analytic (x : PathSpace hp Lift.Data) : AnalyticAt ℂ (N hp) x :=
  ((Lift.poly hp).lift _).analytic x

@[simp] theorem N_zero : N hp 0 = 0 := ((Lift.poly hp).lift _).rem_zero
@[simp] theorem N_deriv : fderiv ℂ (N hp) 0 = 0 := ((Lift.poly hp).lift _).deriv_zero

theorem chart_analytic (y : Param hp) : AnalyticAt ℂ (chart hp) y :=
  sumChart_analytic (product hp) (base hp) (rate hp) (acc hp)
    ((Lift.poly hp).lift _) (input hp) (tangent hp) y

@[simp] theorem chart_zero : chart hp 0 = 0 :=
  sumChart_zero (product hp) (base hp) (rate hp) (acc hp)
    ((Lift.poly hp).lift _) (input hp) (tangent hp)

theorem chart_deriv :
    HasFDerivAt (chart hp) (ContinuousLinearMap.id ℂ (Param hp)) 0 :=
  sumChart_deriv (product hp) (base hp) (rate hp) (acc hp)
    ((Lift.poly hp).lift _) (input hp) (tangent hp)

end ThinFilm.Implicit
