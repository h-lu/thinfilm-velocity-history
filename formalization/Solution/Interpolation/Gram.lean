module

public import Solution.Interpolation.Columns

/-! Nondegeneracy of the weighted Gram matrix. A zero vector of moments
forces the square of the linear combination to vanish on the interval
where the weight is positive. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Cut

variable {w : Window} {k g : ℝ → ℝ} {D : Finset ℝ} (hw : w.Valid)
  (hk : Kernel k g) (hD : Delays w D)

include hw hk hD in
theorem zero_form {u : ℝ → ℝ} (hu : Continuous u) (x : Data D)
    (h₀ : (∫ s, u s ∂dx w.a w.b) = 0)
    (he : ∀ d : ↥D, (∫ s, column w g d s * u s ∂dx w.a w.b) = 0) :
    (∫ s, combination w g x s * u s ∂dx w.a w.b) = 0 := by
  let f := fun (d : ↥D) s => x.2 d * (column w g d s * u s)
  have hi (d : ↥D) (_ : d ∈ Finset.univ) : Integrable (f d) (dx w.a w.b) :=
    cts_dx (continuousOn_const.mul ((column_cts hw hk hD d).mul hu.continuousOn))
  have hex (s : ℝ) : combination w g x s * u s = x.1 * u s + ∑ d : ↥D, f d s := by
    simp only [combination,add_mul,Finset.sum_mul,mul_assoc,f]
  simp_rw [hex]
  rw [integral_add ((cts_dx hu.continuousOn).const_mul _) (integrable_finsetSum _ hi),
    integral_const_mul,h₀,integral_finsetSum _ hi]
  simp only [f,integral_const_mul,he,mul_zero,Finset.sum_const_zero,add_zero]

variable (W : Cut w)

theorem nondegenerate (x : Data D)
    (h₀ : (∫ s, (W.model hw hk hD).basis x s ∂dx w.a w.b) = 0)
    (he : ∀ d : ↥D, (∫ s, column w g d s * (W.model hw hk hD).basis x s ∂dx w.a w.b) = 0) :
    x = 0 := by
  let u := (W.model hw hk hD).basis x
  let f := fun s => combination w g x s * u s
  have hu : Continuous u := ((W.model hw hk hD).smooth x).1.continuous
  have hi := zero_form hw hk hD hu x h₀ he
  have hc : ContinuousOn f (Icc w.a w.b) :=
    (combination_cts hw hk hD x).mul hu.continuousOn
  have hval (s : ℝ) : f s = W.bump s * (combination w g x s)^2 := by
    unfold f u
    rw [value]
    ring
  have hnn : 0 ≤ᵐ[dx w.a w.b] f := by
    filter_upwards with s
    rw [Pi.zero_apply,hval]
    exact mul_nonneg (W.nonneg _) (sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (cts_dx hc)).mp hi
  rw [dx,Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  have hz := Measure.eqOn_Icc_of_ae_eq volume hw.2.2.1.ne hae hc continuousOn_const
  obtain ⟨a,b,hab,hs,hp⟩ := W.positive
  apply Prod.ext
  all_goals
    suffices h : x.1 = 0 ∧ x.2 = 0 by first | exact h.1 | exact h.2
    apply independent_translates k g hk w hw D hD a b hab hs
    intro s hs'
    have hh := hz (Ioo_subset_Icc_self (hs hs'))
    rw [hval] at hh
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (hp s hs').ne')

theorem injective : Function.Injective (W.model hw hk hD).basis := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply W.nondegenerate hw hk hD x
  · simp [hx]
  intro d
  simp [hx]

end ThinFilm.Cut
