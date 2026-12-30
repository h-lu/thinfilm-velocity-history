module

public import Solution.Response.Convolution

/-! The full graph identity (5.6). The flux in the linear trace is
the same second graph coordinate, evaluated before applying ℓ. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Sector Orbit Modes

variable {p : Setting} {η : Profile} {b t : ℝ} (hp : p.Valid)
  {ℓ : V →L[ℂ] ℂ}

def triple (s : ℝ) := (pivot J s, graph nextJ s)
def powers (s : ℝ) := (path s, raised path s, raised (raised path) s)

theorem triple_eq (s : ℝ) (hs : 0 < s) : triple s = powers s :=
  Prod.ext (lift hs) (Prod.ext (propagates.raise.data hs).2.1 (propagates.raise.data hs).2.2)

theorem triple_cts : ContinuousOn triple (Ioi 0) :=
  (singular.2.2.2.1.continuousOn.prodMk propagates.raise.graph_analytic.continuousOn)

include hp in
theorem coordinates (hη : Input p η) (ht : t ∈ p.w.observe) :
    (pivot (Y hp η) t,inX (flux p η t),B (flux p η t)) = mix p η t triple := by
  rw [mix_congr hp ht η triple_eq,pivot_mix hp hη ht,flux_mix hp hη ht,flux,solve_B]
  have ha := mix_int hp hη ht propagates.analytic.continuousOn
  have hb := mix_int hp hη ht propagates.raise.analytic.continuousOn
  have hc := mix_int hp hη ht propagates.raise.raise.analytic.continuousOn
  refine Eq.trans ?_ (integral_pair ha (hb.prodMk hc)).symm
  exact congrArg (Prod.mk (mix p η t path))
    (integral_pair hb hc).symm

theorem identification (hb : Zone b) (hℓ : LinearTrace ℓ)
    (hη : Input p η) (ht : t ∈ p.w.observe) :
    (Edge.trace hp b).linear η t = ℓ (inV (flux p η t)) := by
  have he := graph_data hp hη ht
  exact tendsto_nhds_unique (Edge.linear_mass hp hb hη ht) (hℓ.limit he.1 he.2.1.1 he.2.2)

theorem duhamel (hb : Zone b) (hℓ : LinearTrace ℓ) :
    Duhamel (Implicit.branch hp) (Edge.trace hp b) J ℓ := by
  refine ⟨nextJ,fun _ ht => double ht,fun η hη =>
    ⟨Edge.Z hp η,Implicit.W_mem hp _,Edge.Z_deriv hp η,linear_law hp hη,?_⟩⟩
  intro t ht
  exact ⟨flux p η t,graph_data hp hη ht,identification hp hb hℓ hη ht,
    mix_int hp hη ht triple_cts,coordinates hp hη ht⟩

end ThinFilm.Variation
