module

public import Solution.Orbit.Lift

/-! The singular orbit in the pivot, with a graph-domain representative
for it and for its time derivative, and the exact adjoint testing identity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Sector Modes
variable {t : ℝ}

def path (t : ℝ) := D t seed
def J : Field := rep path
def nextJ : Field := rep (raised path)
theorem propagates : Propagates path := D_prop seed

theorem lift (ht : 0 < t) : pivot J t = path t := (propagates.data ht).2.1
theorem double (ht : 0 < t) : DoubleGraph (J t) (nextJ t) :=
  ⟨(propagates.data ht).1,(propagates.raise.data ht).1,
    (propagates.data ht).2.2.trans (propagates.raise.data ht).2.1.symm⟩

theorem germ (ht : 0 < t) : pivot J =ᶠ[𝓝 t] path := by
  filter_upwards [lt_mem_nhds ht] with r hr
  exact lift hr

theorem dual_rep (ht : 0 < t) (x : X) :
    InV (profileV (dual t x)) ∧ inX (profileV (dual t x)) = (S t).adjoint x :=
  ⟨profileV_in _,dual_eq ht x⟩

theorem singular : SingularOrbit S J := by
  refine ⟨generated,not_in_X,total_bound,fun t ht =>
    (propagates.analytic t ht).congr (germ ht).symm,?_⟩
  intro t ht
  refine ⟨(double ht).1,?_,fun x => ⟨⟨_,dual_rep ht x⟩,fun v hv he => ?_⟩⟩
  · rw [show B (J t) = raised path t from (propagates.data ht).2.2]
    exact (propagates.has ht).congr_of_eventuallyEq (germ ht)
  rw [lift ht]
  exact transpose ht hv he

theorem orbit_split (h : Zone t) (x : X) :
    ‖inner ℂ x (path t)‖ ≤ (8 * √cost + ‖far t‖) * ‖x‖ := by
  obtain ⟨hv,he⟩ := dual_rep h.1 x
  have hd := near hv h
  rw [← transpose h.1 hv he,he,← hv.norm,inV_profileV,mul_assoc] at hd
  apply (norm_le_norm_sub_add _ (inner ℂ ((S t).adjoint x) (far t))).trans
  rw [add_mul]
  refine add_le_add (hd.trans ?_) ((norm_inner_le_norm _ _).trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (dual_norm h.1 x) (by norm_num)
  rw [mul_comm ‖far t‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply ((S t).adjoint.le_opNorm x).trans
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (S_norm _)

theorem path_norm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ‖path t‖ ≤ C * K t := by
  obtain ⟨C,hC,hc⟩ := far_bound
  refine ⟨8 * √cost + C,by positivity,?_⟩
  filter_upwards [eventually_zone,hc] with t h hf
  have hk := h.size.kp
  rcases (norm_nonneg (path t)).eq_or_lt with he|he
  · rw [← he]; positivity
  apply (mul_le_mul_iff_left₀ he).mp
  rw [← sq,← self_re]
  refine ((Complex.re_le_norm _).trans (orbit_split h _)).trans (mul_le_mul_of_nonneg_right ?_ he.le)
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) h.size.k1) hf

end ThinFilm.Orbit
