module

public import Solution.Interpolation.Restriction

/-! Construct the chart inside the actual ball of the prescribed-speed
theorem. Retain the common compact support for both applications. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

variable {p : Setting} {hp : p.Valid} {b : ℝ} {D : Finset ℝ}

structure Chart (hp : p.Valid) (b : ℝ) (D : Finset ℝ) where
  family : Family p.w D
  e : OpenPartialHomeomorph (Data D) (Data D)
  inj : Function.Injective family.basis
  src : 0 ∈ e.source
  tgt : 0 ∈ e.target
  zero : e 0 = 0
  analytic : AnalyticOnNhd ℝ e e.source
  inverse : AnalyticOnNhd ℝ e.symm e.target
  valid : ∀ x ∈ e.source, Small (branch hp) (complexify (family.basis x)) ∧
    e x = dataMap (Edge.trace hp b) D (family.basis x)

namespace Chart

theorem build (hp : p.Valid) (hb : Zone b) (hD : Delays p.w D) :
    Nonempty (Chart hp b D) := by
  obtain ⟨ℓ,hℓ⟩ := linear_trace
  obtain ⟨B,hi,hj⟩ := Family.exists_regular hp hℓ hb hD
  obtain ⟨L,hL⟩ := B.jac_equiv hp hj
  have hd := B.forward_deriv hp hb
  rw [← hL] at hd
  have hc := ((B.coordinates hp).continuous.tendsto 0).norm
  rw [B.coord_zero,norm_zero] at hc
  obtain ⟨e,hs,ht,hz,ha,ha',he⟩ := restricted_inverse L (B.at_zero hp hb hD)
    (B.forward_analytic hp hb) hd (hc.eventually_lt_const (radius_pos hp))
  exact ⟨B,e,hi,hs,ht,hz,ha,ha',fun x hx => ⟨⟨B.input hp x,(he x hx).1⟩,
    (he x hx).2.trans (B.forward_eq hp hb hD (he x hx).1)⟩⟩

theorem interpolation (C : Chart hp b D) :
    Interpolation (branch hp) (Edge.trace hp b) D := by
  refine ⟨C.family.basis,C.e,C.inj,?_,C.family.smooth,C.src,C.tgt,C.zero,
    C.analytic,C.inverse,C.valid⟩
  rw [LinearMap.finrank_range_of_inj C.inj,Module.finrank_prod,Module.finrank_pi]
  simp

end Chart
end ThinFilm
