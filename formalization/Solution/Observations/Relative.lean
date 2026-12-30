module

public import Solution.Observations.Antipodes

/-! Smallness in the Hölder space and in each fixed collection of smooth
seminorms holds simultaneously with membership in the relative domain.
All inverse images are real controls. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Chart

variable {p : Setting} {hp : p.Valid} {b : ℝ} {D : Finset ℝ}
  (C : Chart hp b D) {m k : ℕ} {δ : ℝ} {Ω : Set (U p)}

def allowed (Ω : Set (U p)) (k : ℕ) (δ : ℝ) : Set (Data D) :=
  {y | y ∈ C.e.target ∧ C.coordinate y ∈ Ω ∧
    ‖C.coordinate y‖ < δ ∧ CkSmall (C.historyAt y) k δ}

theorem allowed_nhds (hΩ : Ω ∈ 𝓝[realPart p] 0) (k : ℕ) (hδ : 0 < δ) :
    C.allowed Ω k δ ∈ 𝓝 0 := by
  have hr : Tendsto C.coordinate (𝓝 0) (𝓝[realPart p] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨C.coord_lim,.of_forall fun y => C.family.real hp (C.e.symm y)⟩
  have hn := C.coord_lim.norm
  rw [norm_zero] at hn
  exact (C.e.open_target.eventually_mem C.tgt).and
    ((hr.eventually hΩ).and ((hn.eventually_lt_const hδ).and
      (C.coeff_lim.eventually (C.family.small hδ k))))

theorem observed {M : U p → (Fin m → ℝ)} (hM : ContinuousOn M Ω) :
    ContinuousOn (M ∘ C.coordinate) (C.allowed Ω k δ) := by
  refine hM.comp (f := C.coordinate) ?_ (fun _ h => h.2.1)
  exact (C.family.coordinates hp).continuous.comp_continuousOn
    (C.e.continuousOn_symm.mono (fun _ h => h.1))

end ThinFilm.Chart
