module

public import Solution.Sector.Regularized

/-! Locally uniform limits of the regularized exponentials. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
variable {z : ℂ}

theorem core_cauchy (hz : z ∈ Ω) : CauchySeq (fun n => core n z) := by
  have ha : Antitone step := fun n m h => one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < n+1) (by exact_mod_cast Nat.add_le_add_right h 1)
  apply cauchySeq_of_le_tendsto_0 (fun n => ‖z‖ * (step n + step n))
  · intro i j n hi hj
    rw [dist_eq_norm]
    exact (core_error hz i j).trans (mul_le_mul_of_nonneg_left
      (add_le_add (ha hi) (ha hj)) (norm_nonneg _))
  simpa only [add_zero,mul_zero] using (step_lim.add step_lim).const_mul ‖z‖

def F (z : ℂ) : Op := limUnder atTop fun n => core n z

theorem core_lim (hz : z ∈ Ω) :
    Tendsto (fun n => core n z) atTop (𝓝 (F z)) :=
  (core_cauchy hz).tendsto_limUnder

theorem core_local : TendstoLocallyUniformlyOn core F atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact opened]
  intro K hK hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuousOn_id (s := K))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := step_lim.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro z hz
  refine lt_of_le_of_lt ?_ hn
  have he := (step_lim.add_const (step n)).const_mul C
  rw [zero_add] at he
  rw [dist_eq_norm]
  apply le_of_tendsto_of_tendsto ((core_lim (hK hz)).sub tendsto_const_nhds).norm he
  exact Eventually.of_forall fun m => (core_error (hK hz) m n).trans
    (mul_le_mul_of_nonneg_right (hC _ hz) (add_nonneg (step_pos m).le (step_pos n).le))

theorem core_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (core n) Ω :=
  Eventually.of_forall fun n z _ => (core_has n z).differentiableAt.differentiableWithinAt

theorem F_analytic : AnalyticOnNhd ℂ F Ω :=
  (core_local.differentiableOn core_diff opened).analyticOnNhd opened

def E (z : ℂ) := deriv (deriv F) z

theorem analytic : AnalyticOnNhd ℂ E Ω := F_analytic.deriv.deriv

theorem d_lim (hz : z ∈ Ω) :
    Tendsto (fun n => -(approx n z * (Rn n * inverseX))) atTop (𝓝 (deriv F z)) := by
  have h := (core_local.deriv core_diff opened).tendsto_at hz
  simpa only [Function.comp_apply,core_d] using h

theorem dd_lim (hz : z ∈ Ω) :
    Tendsto (fun n => approx n z * Rn n * Rn n) atTop (𝓝 (E z)) := by
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ ((deriv ∘ core) n) Ω :=
    Eventually.of_forall fun n z _ => (core_d_has n z).differentiableAt.differentiableWithinAt
  have h := ((core_local.deriv core_diff opened).deriv hd opened).tendsto_at hz
  simpa only [Function.comp_apply,(core_d_has _ z).deriv,E] using h

end ThinFilm.Sector
