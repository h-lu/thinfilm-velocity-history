module

public import Solution.Edge.Evaluation
public import Solution.Holomorphic.Uniform

/-! The analytic trace and differentiation under the limit for every
direction of the complex history space. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit Curve

variable {p : Setting} (hp : p.Valid) {t b : ℝ}

theorem analytic (hb : Zone b) {x : U p} (hx : ‖x‖ < radius hp) :
    AnalyticAt ℂ (mapping hp b) x ∧
      ∀ v, Tendsto (fun z => sample hp z (fderiv ℂ (param hp) x v)) (𝓝[>] (0:ℝ))
        (𝓝 (fderiv ℂ (mapping hp b) x v)) := by
  refine Holomorphic.uniform (C := c₂ hb * cost p hb) (in_ball hp hx).2
    (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball,dist_zero_right]))
    (sample_limit hp hb) ?_
  intro v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  change ‖(mapping hp b v).val‖ ≤ _
  rw [map_val hp hb hv]
  exact (theta_bound (in_ball hp hv).1 hb).2

def obsJet := (curves (obsTime hp) ℂ).subtypeL

def trace (b : ℝ) : TraceMap p where
  θ u := theta hp b (param hp (control p u))
  analyticΘ := obsJet hp ∘ mapping hp b
  linear η := path (fderiv ℂ (mapping hp b) 0 (control p η))

theorem trace_analytic (hb : Zone b) {x : U p} (hx : ‖x‖ < radius hp) :
    AnalyticAt ℂ (trace hp b).analyticΘ x :=
  ((obsJet hp).analyticAt _).comp (analytic hp hb hx).1

theorem trace_coord (hb : Zone b) {u : Profile} (hu : Small (branch hp) u) :
    (trace hp b).analyticΘ (control p u) = jet 0 p.α p.w.observe ((trace hp b).θ u) :=
  map_val hp hb hu.2

theorem origin : ‖(0:U p)‖ < radius hp := by rw [norm_zero]; exact radius_pos hp

theorem derivative {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → G} {x : E} {D : E →L[ℂ] G}
    (hd : HasFDerivAt f D x) : fderiv ℂ f x = D := hd.fderiv

theorem trace_deriv (hb : Zone b) (η : Profile) :
    fderiv ℂ (trace hp b).analyticΘ 0 (control p η) =
      jet 0 p.α p.w.observe ((trace hp b).linear η) := by
  have hd := (obsJet hp).hasFDerivAt.comp 0
    (analytic hp hb (origin hp)).1.differentiableAt.hasFDerivAt
  change fderiv ℂ (obsJet hp ∘ mapping hp b) 0 (control p η) = _
  rw [derivative hd]
  exact (Curve.data _).2.symm

def Z (η : Profile) := W hp (drive hp (control p η))

theorem Z_deriv (η : Profile) :
    fderiv ℂ (branch hp).analyticW 0 (control p η) = eJet p (Z hp η) := by
  change fderiv ℂ (coords hp) 0 (control p η) = _
  rw [coords_deriv]
  rfl

theorem linear_mass (hb : Zone b) {η : Profile} (hη : Input p η) (ht : t ∈ p.w.observe) :
    Tendsto (scaled (linearMass p η (Z hp η) t)) (𝓝[>] 0) (𝓝 ((trace hp b).linear η t)) := by
  have hd := (analytic hp hb (origin hp)).2 (control p η)
  rw [derivative (param_deriv hp)] at hd
  have hm : linearMass p η (Z hp η) t = Z hp η t := by
    ext1 z
    simp [linearMass,hη.tail hp ht]
  rw [hm]
  apply (((ev (F := ℂ) (c := obsTime hp) t).continuous.tendsto _).comp hd).congr'
  filter_upwards [wet_eventually] with z hz using eval_sample hp _ (Ioo_subset_Ioc_self hz) ht

end ThinFilm.Edge
