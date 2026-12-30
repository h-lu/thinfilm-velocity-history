module

public import Solution.Log.Comparison

/-! Lemma 5.3. The estimate is on k itself. Unboundedness of g follows
separately from the mean value inequality. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open LogTest Modes
variable {k g : ℝ → ℝ}

theorem Kernel.estimate (h : Kernel k g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |k t - Real.log (1 / t)| ≤ C * √(Real.log (1 / t)) := by
  obtain ⟨J,ℓ,⟨S,hs⟩,ho,hl,hk,_⟩ := h
  obtain ⟨C,hC,hc⟩ := orbit_comparison hl ho (fun t ht => (hs.2.2.2.2 t ht).1.1)
  have hp := logCost_pos
  refine ⟨(C + logCost)*√3,by positivity,?_⟩
  obtain ⟨b,hb⟩ := eventually_zone.exists
  filter_upwards [eventually_size,hc,small hb.1] with t ht hu hd
  rw [← hk _ ht.pos, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
  rw [mul_assoc,← scale_eq ht,add_mul]
  apply (abs_sub_le _ (mass (splitAt t)) _).trans
  exact add_le_add hu (mass_error ht (hb.2 _ (Ioo_subset_Ioc_self hd)))

theorem Kernel.grows (h : Kernel k g) : Tendsto k (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨C,hC,hc⟩ := h.estimate
  have ht : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] (0 : ℝ)) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  apply tendsto_atTop.2
  intro M
  filter_upwards [hc,ht.eventually (eventually_ge_atTop ((2*C)^2)),
    ht.eventually (eventually_ge_atTop (2*M))] with t he hl hm
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq (by positivity)] at hs
  have hu := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log (1/t)))
  rw [Real.mul_self_sqrt (le_trans (sq_nonneg _) hl)] at hu
  linarith [(abs_le.mp he).1]

/-- Lemma 5.3. The error concerns the primitive k. No derivative asymptotic is assumed. -/
theorem logarithmic_singularity (k g : ℝ → ℝ) (h : Kernel k g) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |k t - Real.log (1 / t)| ≤ C * Real.sqrt (Real.log (1 / t))) ∧
    ∀ b > 0, ∀ M : ℝ, ∃ t ∈ Ioo 0 b, M < |g t| := by
  refine ⟨h.estimate,fun b hb M => ?_⟩
  have hg := h.grows
  obtain ⟨J,ℓ,_,_,_,_,hk,_,he⟩ := h
  by_contra! hu
  have hx : b/2 ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  have hm : 0 ≤ M := (abs_nonneg _).trans (hu _ hx)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) : ‖deriv k t‖ ≤ M := by
    simpa only [he t ht.1,abs_neg,Real.norm_eq_abs] using hu t ht
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
    (hg.eventually (eventually_gt_atTop (k (b/2) + M*b)))).exists
  have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioo 0 b)
    (fun t ht => (hk t ht.1).differentiableAt) hd (convex_Ioo _ _) hx ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hbd
  have hd' : |t - b/2| ≤ b := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  linarith [(le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_left hd' hm))]

end ThinFilm
