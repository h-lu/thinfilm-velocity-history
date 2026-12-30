module

public import Solution.Implicit.Chart
public import Solution.Implicit.Inversion

/-! Analytic parameters for all controls in an open neighborhood of zero.
We record the differential here, prior to extracting any scalar trace. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve

variable {p : Setting} (hp : p.Valid)

theorem zero_image {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) : A 0 = 0 := map_zero A

theorem parameter_exists : ∃ f : U p → Param hp,
    f 0 = 0 ∧ AnalyticAt ℂ f 0 ∧ HasFDerivAt f (drive hp) 0 ∧
    ∀ᶠ x in 𝓝 (0 : U p), chart hp (f x) = drive hp x := by
  obtain ⟨g,h0,ha,hd,_,hr⟩ := invert_analytic (ContinuousLinearEquiv.refl ℂ (Param hp))
    (chart_zero hp) (chart_analytic hp 0) (chart_deriv hp)
  have he : drive hp 0 = 0 := zero_image (drive hp)
  have ht : Tendsto (drive hp) (𝓝 0) (𝓝 0) := he ▸ (drive hp).continuous.tendsto 0
  refine ⟨g ∘ drive hp,by rw [Function.comp_apply,he,h0],?_,?_,ht.eventually hr⟩
  · exact (show AnalyticAt ℂ g (drive hp 0) from he.symm ▸ ha).comp ((drive hp).analyticAt _)
  · have h : HasFDerivAt g (ContinuousLinearMap.id ℂ _) (drive hp 0) := by rw [he]; exact hd
    exact h.comp _ (drive hp).hasFDerivAt

def param := (parameter_exists hp).choose

@[simp] theorem param_zero : param hp 0 = 0 := (parameter_exists hp).choose_spec.1

theorem param_analytic : AnalyticAt ℂ (param hp) 0 := (parameter_exists hp).choose_spec.2.1

theorem param_deriv : HasFDerivAt (param hp) (drive hp) 0 :=
  (parameter_exists hp).choose_spec.2.2.1

theorem param_law : ∀ᶠ x in 𝓝 (0 : U p), chart hp (param hp x) = drive hp x :=
  (parameter_exists hp).choose_spec.2.2.2

theorem param_limit : Tendsto (param hp) (𝓝 0) (𝓝 0) := by
  have h := (param_analytic hp).continuousAt.tendsto
  rwa [param_zero] at h

def coords (x : U p) := coord hp (param hp x)

theorem coords_analytic : AnalyticAt ℂ (coords hp) 0 :=
  ((coord hp).analyticAt _).comp (param_analytic hp)

theorem coords_deriv : fderiv ℂ (coords hp) 0 = (coord hp).comp (drive hp) :=
  ((coord hp).hasFDerivAt.comp _ (param_deriv hp)).fderiv

end ThinFilm.Implicit
