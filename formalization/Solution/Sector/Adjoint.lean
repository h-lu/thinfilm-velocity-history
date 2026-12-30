module

public import Solution.Sector.Decay

/-! The inverse for the adjoint form and concrete V coordinates of the
two smoothed orbits. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open ContinuousLinearMap
variable {t : ℝ}

def starInv : X →L[ℂ] V :=
  (formOp_lower.adjoint.equiv zero_lt_one).symm.toContinuousLinearMap.comp embedding.adjoint

theorem star_form (x : X) : formOp.adjoint (starInv x) = embedding.adjoint x :=
  formOp_lower.adjoint.solve zero_lt_one _

theorem star_embed (x : X) : embedding (starInv x) = inverseX.adjoint x := by
  apply ext_inner_left ℂ
  intro y
  rw [← adjoint_inner_left,← formOp_weakInverse,← adjoint_inner_right,star_form,
    adjoint_inner_right,adjoint_inner_right]
  rfl

theorem star_coercive (x : X) :
    ‖starInv x‖^2 ≤ (inner ℂ (inverseX.adjoint x) x).re := by
  have h := formOp_lower.adjoint (starInv x)
  rw [one_mul,star_form,adjoint_inner_right,star_embed] at h
  exact h

def lifted (t : ℝ) : X →L[ℂ] V := weakInverse.comp (D t)
def dual (t : ℝ) : X →L[ℂ] V := starInv.comp (D t).adjoint

theorem lift_eq (ht : 0 < t) (x : X) : embedding (lifted t x) = S t x :=
  congrArg (fun L : Op => L x) (SD ht)

theorem dual_eq (ht : 0 < t) (x : X) : embedding (dual t x) = (S t).adjoint x := by
  rw [dual,comp_apply,star_embed,← DS ht]
  change _ = ((D t).comp inverseX).adjoint x
  rw [adjoint_comp,comp_apply]

theorem dual_form (t : ℝ) (x : X) : formOp.adjoint (dual t x) = embedding.adjoint ((D t).adjoint x) :=
  star_form _

theorem dual_coercive (ht : 0 < t) (x : X) :
    ‖dual t x‖^2 ≤ (inner ℂ ((S t).adjoint x) ((D t).adjoint x)).re := by
  rw [← dual_eq ht, dual,comp_apply,star_embed]
  exact star_coercive _

theorem lift_coercive (ht : 0 < t) (x : X) :
    ‖lifted t x‖^2 ≤ (inner ℂ (S t x) (D t x)).re := by
  rw [← lift_eq ht]
  exact inverse_coercive _

theorem lift_dom (ht : 0 < t) (x : X) :
    InD (solve (D t x)) ∧ inX (solve (D t x)) = S t x ∧ B (solve (D t x)) = D t x :=
  ⟨solve_in _,lift_eq ht x,solve_B _⟩

theorem dual_unique (ht : 0 < t) {x : X} {v : Profile} (hv : InV v)
    (he : inX v = (S t).adjoint x) : inV v = dual t x :=
  embedding_injective (hv.embedding.trans (he.trans (dual_eq ht x).symm))

end ThinFilm.Sector
