module

public import Solution.Space.Square

/-! Passing to the dry endpoint using integrals over truncated intervals.
The convergence lemmas also apply to complex-valued integrands. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b c : ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}

omit [NormedSpace ℝ F] in
theorem dx_interval (hab : a ≤ b) (hf : Integrable f (dx a b)) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf

theorem dx_split (hc : c ∈ Icc a b) (hf : Integrable f (dx a b)) :
    (∫ x, f x ∂dx a c) + (∫ x, f x ∂dx c b) = ∫ x, f x ∂dx a b := by
  rw [← integral_dx hc.1, ← integral_dx hc.2, ← integral_dx (hc.1.trans hc.2)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (dx_interval hc.1 (hf.mono_measure (dx_le le_rfl hc.2)))
    (dx_interval hc.2 (hf.mono_measure (dx_le hc.1 le_rfl)))

theorem prim_continuous (hab : a ≤ b) (hf : Integrable f (dx a b)) :
    ContinuousOn (primitive a f) (Icc a b) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (dx_interval hab hf)
  rw [← uIcc_of_le hab] at hi ⊢
  exact intervalIntegral.continuousOn_primitive_interval hi

theorem dx_small (hab : a < b) (hf : Integrable f (dx a b)) :
    Tendsto (fun c => ∫ x, f x ∂dx a c) (𝓝[>] a) (𝓝 0) := by
  have h : Tendsto (primitive a f) (𝓝[>] a) (𝓝 (primitive a f a)) :=
    (prim_continuous hab.le hf a (left_mem_Icc.mpr hab.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  rw [primitive_self] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hab] with c hc using integral_dx hc.1.le f

theorem dx_limit (hab : a < b) (hf : Integrable f (dx a b)) :
    Tendsto (fun c => ∫ x, f x ∂dx c b) (𝓝[>] a) (𝓝 (∫ x, f x ∂dx a b)) := by
  have h := (dx_small hab hf).const_sub (∫ x, f x ∂dx a b)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hab] with c hc
  rw [← dx_split (Ioo_subset_Icc_self hc) hf, add_sub_cancel_left]

end

variable {f : ℝ → ℝ} {C : ℝ}

theorem dx_bounded (hab : a < b) (hf : ∀ c ∈ Ioo a b, Integrable f (dx c b))
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hb : ∀ᶠ c in 𝓝[>] a, (∫ x, f x ∂dx c b) ≤ C) : Integrable f (dx a b) := by
  classical
  let κ := fun c => if c ∈ Ioo a b then c else b
  have ht : Tendsto κ (𝓝[>] a) (𝓝 a) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with c hc
    simp only [κ, hc, ite_true, id_eq]
  have hi (c : ℝ) : IntegrableOn f (Ioc (κ c) b) := by
    by_cases hc : c ∈ Ioo a b
    · simp only [κ, hc, ite_true]
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hf c hc
    · simp only [κ, hc, ite_false, Ioc_self, integrableOn_empty]
  rw [dx, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) hi ht
  filter_upwards [Ioo_mem_nhdsGT hab, hb] with c hc hC
  simp only [κ, hc, ite_true, integral_Ioc_eq_integral_Ioo]
  apply le_trans (le_of_eq _) hC
  apply integral_congr_ae
  filter_upwards [dx_ae c b] with x hx
  exact Real.norm_of_nonneg (hn _ ⟨hc.1.trans hx.1, hx.2⟩)

theorem dx_of_limit (hab : a < b) (hf : ∀ c ∈ Ioo a b, Integrable f (dx c b))
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (ht : Tendsto (fun c => ∫ x, f x ∂dx c b) (𝓝[>] a) (𝓝 C)) :
    Integrable f (dx a b) ∧ (∫ x, f x ∂dx a b) = C := by
  have hi := dx_bounded hab hf hn (ht.eventually_le_const (lt_add_one C))
  exact ⟨hi, tendsto_nhds_unique (dx_limit hab hi) ht⟩

end ThinFilm
