module

public import Solution.Graph.Cofactors
public import Solution.Graph.Variation

/-! Restriction to a subinterval of the singular pivot. The same
calculation is used for the three cofactor integrals and for the part
of H away from the edge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b : ℝ} {m : ℝ → ℝ} {u : Profile}

def band (a b : ℝ) (m : ℝ → ℝ) : Profile := (Ioo a b).indicator (complexify m)

theorem band_square (a b : ℝ) (m : ℝ → ℝ) :
    (fun z => ‖band a b m z‖^2 / H z^3) = (Ioo a b).indicator (fun z => m z^2 / H z^3) := by
  ext1 z
  by_cases hz : z ∈ Ioo a b
  · simp only [band, indicator_of_mem hz, complexify, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [band, indicator_of_notMem hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]

theorem band_lp (ha : 0 < a) (hb : b ≤ R) (hm : ContinuousOn m (Ioc 0 R)) :
    MemLp (band a b m) 2 weight := by
  have ht := Icc_subset_Ioc ha hb
  have hi : MemLp (band a b m) 2 (dx 0 R) := by
    rw [band, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, dx,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha.le hb)]
    exact memLp_cts (Complex.continuous_ofReal.comp_continuousOn (hm.mono ht))
  rw [weight_mem hi.aestronglyMeasurable, band_square,
    integrable_indicator_iff measurableSet_Ioo, IntegrableOn, dx,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha.le hb)]
  have h : ContinuousOn (fun z => m z ^ 2 / H z ^ 3) (Icc a b) :=
    ((hm.mono ht).pow 2).div ((Airy.wave_continuous.mono
      (Icc_subset_Icc ha.le hb)).pow 3) fun _ hz => pow_ne_zero _ (Airy.positive (ht hz)).ne'
  exact (memLp_cts h).integrable (by norm_num)

theorem band_norm (ha : 0 < a) (hb : b ≤ R) (hm : ContinuousOn m (Ioc 0 R)) :
    ‖inX (band a b m)‖^2 = ∫ z, m z ^ 2 / H z ^ 3 ∂dx a b := by
  rw [inX_norm_sq (band_lp ha hb hm), band_square, integral_indicator measurableSet_Ioo,
    dx, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha.le hb)]
  rfl

theorem band_pair (ha : 0 < a) (hb : b ≤ R) (hm : ContinuousOn m (Ioc 0 R))
    (hu : MemLp u 2 weight) :
    inner ℂ (inX (band a b m)) (inX u) =
      ∫ z, (m z : ℂ) * (u z / (H z : ℂ)^3) ∂dx a b := by
  have he : (fun z => u z * conj (band a b m z) / (H z : ℂ)^3) =
      (Ioo a b).indicator (fun z => (m z : ℂ) * (u z / (H z : ℂ)^3)) := by
    ext1 z
    by_cases hz : z ∈ Ioo a b
    · simp only [band, indicator_of_mem hz, complexify, Complex.conj_ofReal]
      ring
    · simp only [band, indicator_of_notMem hz, map_zero, mul_zero, zero_div]
  rw [inX_inner (band_lp ha hb hm) hu, he, integral_indicator measurableSet_Ioo,
    dx, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha.le hb)]
  rfl

namespace Modes

theorem term_norm_bound (y : Profile) (ha : 0 < a) (hb : b ≤ R)
    (hm : ContinuousOn m (Ioc 0 R)) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫ z, m z ^ 2 / H z ^ 3 ∂dx a b) ≤ C^2) :
    ‖∫ z, term m y z ∂dx a b‖ ≤ C * ‖B y‖ := by
  have he := band_pair ha hb hm (Lp.memLp (B y))
  rw [inX_repr] at he
  change inner ℂ _ _ = ∫ z, term m y z ∂dx a b at he
  rw [← he]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [← sq_le_sq₀ (norm_nonneg _) hC, band_norm ha hb hm]

end Modes
end ThinFilm
