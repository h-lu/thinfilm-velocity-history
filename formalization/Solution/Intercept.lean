module

public import Solution.Edge.Real

/-! Proposition 4.1 with a common analytic ball and the actual
differentials of the solution and trace maps. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

namespace Edge
variable {p : Setting} (hp : p.Valid) {b : ℝ}

theorem trace_zero (hb : Zone b) : EqOn ((trace hp b).θ 0) 0 p.w.observe := by
  have h : Small (branch hp) 0 := ⟨Input.zero p,by rw [Input.control_zero]; exact origin hp⟩
  intro t ht
  have he := linear_limit (ready hp h) hb (Still.of_obs (ready hp h) ht)
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [Airy.wet_eventually] with z hz
  rw [Input.control_zero,param_zero,scaled_eq,dz_congr 1 (W_rest hp (hp.1.tail ht))
    (Ioo_subset_Icc_self hz)]
  simp [dz]

theorem uniform (hb : Zone b) :
    TendstoUniformlyOn (fun z u => jet 0 p.α p.w.observe (quotient (branch hp) u z))
      (fun u => jet 0 p.α p.w.observe ((trace hp b).θ u)) (𝓝[>] 0)
        {u | Small (branch hp) u} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT hb.1,(error_limit p hb).eventually_lt_const hε] with z hz he
  intro u hu
  rw [HolderPath.jet_eq (Q_eq hp hu z)]
  exact (Q_dist (ready hp hu) hb hz).trans_lt he

theorem edge_trace (hb : Zone b) : EdgeTrace (branch hp) (trace hp b) := by
  refine ⟨trace_zero hp hb,?_,uniform hp hb,fun _ hu => physical_trace hp hb hu,?_⟩
  · intro u hu
    have h := ready hp hu
    exact ⟨(theta_bound h hb).1,fun z hz => (Q_holder h hz).congr (Q_eq hp hu z).symm,
      (uniform hp hb).tendsto_at hu,trace_analytic hp hb hu.2,trace_coord hp hb hu⟩
  intro η hη
  exact ⟨(Curve.data _).1,trace_deriv hp hb η,Z hp η,W_mem hp _,Z_deriv hp η,
    fun _ ht => linear_mass hp hb hη ht⟩

end Edge

/-- Proposition 4.1 for the local branch of Proposition 3.3, with both witnesses supplied. -/
theorem edge_intercept (p : Setting) (hp : p.Valid) :
    ∃ (A : Branch p) (L : TraceMap p), LocalSolution A ∧ EdgeTrace A L := by
  obtain ⟨b,hb⟩ := eventually_zone.exists
  exact ⟨branch hp,Edge.trace hp b,local_solution hp,Edge.edge_trace hp hb⟩

end ThinFilm
