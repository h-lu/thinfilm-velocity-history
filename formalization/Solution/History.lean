module

public import Solution.Response.Kernel

/-! Proposition 5.2, on all positive lags and with the order of the
kernel and window quantifiers as in the approved statement. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Orbit Modes

theorem Variation.response_eq {p : Setting} (hp : p.Valid) {b : ℝ} (hb : Zone b)
    {ℓ : V →L[ℂ] ℂ} (hℓ : LinearTrace ℓ) :
    Response (Edge.trace hp b) (response ℓ) := by
  intro η hη t ht
  rw [identification hp hb hℓ hη ht,Variation.flux,solve,inV_profileV]
  have he := commute hp hη ht (observe ℓ) (g := complexify (response ℓ))
    propagates.raise.raise.analytic.continuousOn (fun _ hr => (response_value hℓ hr).symm)
  apply he.trans
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_eq_mul,mul_comm,complexify]

/-- Proposition 5.2. A single response kernel works for all observation windows. -/
theorem history_response :
    ∃ J ℓ k g, KernelData J ℓ k g ∧ ∀ p : Setting, p.Valid →
      ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L ∧
        Duhamel A L J ℓ ∧ Response L g := by
  obtain ⟨ℓ,hℓ⟩ := linear_trace
  obtain ⟨b,hb⟩ := eventually_zone.exists
  exact ⟨J,ℓ,kernel ℓ,response ℓ,kernel_data hℓ,fun _ hp =>
    ⟨Implicit.branch hp,Edge.trace hp b,Implicit.local_solution hp,Edge.edge_trace hp hb,
      Variation.duhamel hp hb hℓ,Variation.response_eq hp hb hℓ⟩⟩

end ThinFilm
