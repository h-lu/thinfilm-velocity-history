module

public import Solution.Definitions

/-! The terminal profiles have the same mass. A strict inequality at one
interior point forces the opposite strict inequality elsewhere. -/
public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

theorem Sobolev.continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a b : ℝ} {f : ℝ → F} (h : Sobolev n a b f) (hn : 0 < n) (hab : a ≤ b) :
    ContinuousOn f (Icc a b) := by
  simpa only [iteratedDerivWithin_zero, uIcc_of_le hab] using (h.1 0 hn).continuousOn

private theorem negative_of_zero_mass {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : (∫ x in a..b, f x) = 0)
    (hne : ∃ x ∈ Ioo a b, f x ≠ 0) : ∃ x ∈ Ioo a b, f x < 0 := by
  by_contra! h
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono h
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hn
    (hc.intervalIntegrable_of_Icc hab.le)).mp hi
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
  obtain ⟨x, hx, hx'⟩ := hne
  exact hx' (Measure.eqOn_Icc_of_ae_eq volume hab.ne he hc continuousOn_const
    (Ioo_subset_Icc_self hx))

variable {p : Setting} {A : Branch p} {L : TraceMap p} {F : Set ℝ} {u : ℝ → ℝ}

theorem Run.realSolution (hu : Run A L F u) : RealSolution A u :=
  hu.2.2.2.2.2.2.2.1

theorem Run.realTrace (hu : Run A L F u) : RealTrace A L u :=
  hu.2.2.2.2.2.2.2.2

theorem Window.Valid.atT {w : Window} (hw : w.Valid) : w.T ∈ w.times :=
  ⟨hw.1.le, hw.2.2.2.2.le⟩

theorem Window.Valid.observedT {w : Window} (hw : w.Valid) : w.T ∈ w.observe :=
  ⟨le_rfl, hw.2.2.2.2.le⟩

theorem Run.continuous_terminal (hu : Run A L F u) (hw : p.w.Valid) (hR : 0 < R) :
    ContinuousOn (filmH A u p.w.T) (Icc 0 R) :=
  ((hu.realSolution.2.1.1.1 _ hw.atT).1).continuous (by decide) hR.le

theorem Run.mass (hu : Run A L F u) (hw : p.w.Valid) :
    (∫ z in (0 : ℝ)..R, filmH A u p.w.T z) = ∫ z in (0 : ℝ)..R, H z :=
  (hu.realSolution.2.2.1 _ hw.atT).2.1

/-- Discussion following Theorem 1.1. If both initial observation readings vanish,
the terminal difference is smaller than the intercept scale, yet has both signs. -/
theorem terminal_redistribution {p : Setting} (hp : p.Valid) (href : Reference)
    (A : Branch p) (L : TraceMap p) (hA : LocalSolution A) (hL : EdgeTrace A L)
    (F : Set ℝ) (u v : ℝ → ℝ) (hu : Run A L F u) (hv : Run A L F v)
    (hu₀ : reading L u p.w.T = 0) (hv₀ : reading L v p.w.T = 0)
    (r : ℝ) (hr : 0 < r) (hdiff : Separated A u v r) :
    Tendsto (fun z => difference A u v z * K z ^ 2 / z) (𝓝[>] 0) (𝓝 0) ∧
    (∫ z in (0 : ℝ)..R, difference A u v z) = 0 ∧
    (∃ z ∈ Ioo 0 R, 0 < difference A u v z) ∧
    (∃ z ∈ Ioo 0 R, difference A u v z < 0) := by
  -- The physical laws and the interior witness are already included in the runs and separation.
  clear hA hL hr
  have hcu := hu.continuous_terminal hp.1 href.1
  have hcv := hv.continuous_terminal hp.1 href.1
  have hc : ContinuousOn (difference A u v) (Icc 0 R) := hcu.sub hcv
  have hi : (∫ z in (0 : ℝ)..R, difference A u v z) = 0 := by
    unfold difference
    rw [intervalIntegral.integral_sub (hcu.intervalIntegrable_of_Icc href.1.le)
      (hcv.intervalIntegrable_of_Icc href.1.le), hu.mass hp.1, hv.mass hp.1, sub_self]
  refine ⟨?_, hi, ?_, negative_of_zero_mass href.1 hc hi hdiff.2.2⟩
  · have h := ((hu.realTrace _ hp.1.observedT).2.2).sub
      ((hv.realTrace _ hp.1.observedT).2.2)
    simpa only [hu₀, hv₀, sub_zero, difference, ← sub_div, ← sub_mul, sub_sub_sub_cancel_right] using h
  · have hi' : (∫ z in (0 : ℝ)..R, -difference A u v z) = 0 := by
      rw [intervalIntegral.integral_neg, hi, neg_zero]
    obtain ⟨z, hz, hn⟩ := hdiff.2.2
    obtain ⟨x, hx, hx'⟩ := negative_of_zero_mass href.1 hc.neg hi' ⟨z, hz, neg_ne_zero.mpr hn⟩
    exact ⟨x, hx, neg_lt_zero.mp hx'⟩

end ThinFilm
