module

public import Solution.Physical.Branch

/-! Proposition 3.3. The local branch, full analytical class, real
evolution, moving boundaries, and continuation after the forcing stops. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit

theorem Implicit.local_solution {p : Setting} (hp : p.Valid) :
    LocalSolution (branch hp) := by
  refine ⟨Input.zero p,Input.control_zero p,radius_pos hp,radius_lt hp,Uniqueness.bound_pos hp,
    Lift.admissible hp,(Lift.admissible hp).memX,fun _ ht => at_rest hp ht,?_,?_,?_⟩
  · intro u hu
    have h := ready hp hu
    exact ⟨h.toFits.root_reg,h.toFits.solves,W_mem hp _,h.proper,h.uniqueness,
      ((coord hp).analyticAt _).comp (in_ball hp (x := control p u) hu.2).2,
      coord_eq hp _,h.toFits.excess_law,q_holder hp _,fun t ht =>
        ⟨q_in hp _ t,h.q_eq ht,h.close t ht⟩,h.boundary⟩
  · intro u hu
    have h := physical hp hu
    exact ⟨fun _ ht _ hz => ⟨h.ht_cast ht hz,h.q_cast ht hz⟩,h.film,h.balance,h.leading⟩
  intro u v hu hv
  have h := ready hp hu
  have k := ready hp hv
  exact Uniqueness.continuation hp hu.1 hv.1 h.toFits.solves k.toFits.solves h.proper k.proper

/-- Proposition 3.3, including existence on the whole prescribed time interval. -/
theorem prescribed_speed (p : Setting) (hp : p.Valid) : ∃ A : Branch p, LocalSolution A := by
  exact ⟨branch hp,local_solution hp⟩

end ThinFilm
