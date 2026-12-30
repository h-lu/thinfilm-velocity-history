module

public import Solution.Time.Energy

/-! Closedness and exactness of the coordinates for the three time spaces
and the spatial form domain. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

/-- Representation obligation for (2.4), (3.2) and Proposition 4.1. The span
and ambient normed spaces contribute no spurious inputs, tests or limits.
Representatives in space and time are compared only on the physical intervals. -/
theorem coordinate_fidelity (p : Setting) (hp : p.Valid) :
    IsClosed (U p : Set (Jet 2 ℂ)) ∧
    (∀ x : U p, ∃! u, Input p u ∧ control p u = x) ∧
    (∀ u v, Input p u → Input p v → ∀ c : ℂ,
      Input p (c • u + v) ∧ control p (c • u + v) = c • control p u + control p v) ∧
    IsClosed (V : Set (Lp ℂ 2 (dx 0 R))) ∧
    (∀ x : V, ∃ v, InV v ∧ inV v = x ∧
      ∀ y, InV y → inV y = x → EqOn y v (Icc 0 R)) ∧
    IsClosed (eJet p '' {W | InE p W}) ∧
    (∀ W Z, InE p W → InE p Z →
      (eJet p W = eJet p Z ↔ ∀ t ∈ p.w.times, EqOn (W t) (Z t) (Icc 0 R))) ∧
    IsClosed (jet 0 p.α p.w.observe '' {f : Profile | HolderPath 0 p.α p.w.observe f}) := by
  refine ⟨controls_closed hp,?_,?_,?_,?_,InE.closed hp,fun _ _ hW hZ => hW.eq_iff hZ,
    jet_closed 0 p.α hp.1.2.2.2.2 ℂ⟩
  · intro x
    obtain ⟨hu,he⟩ := history_data hp x
    exact ⟨history x,⟨hu,he⟩,fun _ h => h.1.injective hu hp (h.2.trans he.symm)⟩
  · intro u v hu hv c
    refine ⟨(hu.smul hp c).add hv hp,?_⟩
    rw [(hu.smul hp c).control_add hv hp,hu.control_smul hp]
  · rw [V_eq_ker]
    exact endMoment.isClosed_ker
  intro x
  refine ⟨profileV x,profileV_in x,inV_profileV x,?_⟩
  rintro y hy rfl
  exact hy.profile.symm

end ThinFilm
