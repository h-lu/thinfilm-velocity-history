module

public import Solution.Log.Difference

/-! The error between tests is O(√K) in X. The sign convention in
the comparison is chosen to match the test-first Hilbert product. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.LogTest
open Modes Airy

variable {δ b : ℝ}

def area := ∫ z, H z ∂dx 0 R
theorem area_nn : 0 ≤ area := integral_nonneg (fun _ => wave_nonneg _)
theorem area_int : Integrable H (dx 0 R) :=
  (memLp_cts wave_continuous).integrable (by norm_num)

theorem area_le {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ R) : (∫ z, H z ∂dx a c) ≤ area :=
  integral_mono_measure (dx_le ha hc) (.of_forall wave_nonneg) area_int

theorem error_left (h : Zone δ) (hi : Integrable (errorSq δ b) (dx 0 δ)) :
    (∫ z, errorSq δ b z ∂dx 0 δ) ≤ 4*K δ := by
  have hd := h.1
  have hh := dx_K h
  apply (integral_mono_ae hi (hh.1.const_mul (2/δ))
    ((dx_ae 0 δ).mono fun _ hz => error_left_point h hz)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 2/δ)).trans_eq (by field_simp; ring)

theorem error_right (hd : 0 < δ) (h : Zone b) (hi : Integrable (errorSq δ b) (dx b R)) :
    (∫ z, errorSq δ b z ∂dx b R) ≤ 1/b^2 * area := by
  have hb := h.1
  apply (integral_mono_ae hi ((area_int.mono_measure (dx_le hb.le le_rfl)).const_mul (1/b^2))
    ((dx_ae b R).mono fun _ hz => error_right_point hd hb hz)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (area_le hb.le le_rfl) (by positivity)

theorem error_middle (hd : δ ∈ Ioo 0 b) (h : Zone b)
    (hi : Integrable (errorSq δ b) (dx δ b)) :
    (∫ z, errorSq δ b z ∂dx δ b) ≤ 96 + 6*K δ + 3/b^2 * area := by
  have hp := hd.1
  have hb := h.1
  have hk := (h.2 _ (Ioo_subset_Ioc_self hd)).kp
  have he := dx_invK4 h
  have hi₁ := (he.1.mono_measure (dx_le hp.le (le_refl b))).const_mul 96
  have hi₂ := (inv_sq_int (b := b) hp).const_mul (6 * δ * K δ)
  have hi₃ := (area_int.mono_measure (dx_le hp.le h.right.2)).const_mul (3/b^2)
  have hi₄ : Integrable (fun z => 96 * (1 / (z*K z^4)) + 6 * δ * K δ * (1/z^2)) (dx δ b) :=
    hi₁.add hi₂
  apply (integral_mono_ae hi (hi₄.add hi₃) ((dx_ae δ b).mono fun _ hz =>
    error_middle_point h hp hz)).trans
  change (∫ z, 96*(1/(z*K z^4)) + 6*δ*K δ*(1/z^2) + 3/b^2*H z ∂dx δ b) ≤ _
  rw [integral_add hi₄ hi₃, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
    integral_const_mul]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
    (area_le hp.le h.right.2) (by positivity))
  · apply mul_le_of_le_one_right (by norm_num)
    have hnn : ∀ᵐ x ∂dx 0 b, 0 ≤ 1/(x*K x^4) := by
      filter_upwards [dx_ae 0 b] with x hx
      have hx' := hx.1
      positivity
    apply (integral_mono_measure (dx_le hp.le le_rfl) hnn he.1).trans
    rw [he.2]
    exact inv_le_one_of_one_le₀ h.size.k1
  · exact (mul_le_mul_of_nonneg_left (dx_inv_power hp hd.2.le)
      (by positivity : 0 ≤ 6 * δ * K δ)).trans_eq (by field_simp)

theorem error_total (hd : δ ∈ Ioo 0 b) (h : Zone b) (hv : InV (test δ)) :
    (∫ z, errorSq δ b z ∂dx 0 R) ≤ (106 + 4/b^2*area)*K δ := by
  have hi := error_integrable hv hd.1 h
  have hl := hi.mono_measure (dx_le le_rfl h.right.2)
  have h₁ := error_left (h.mono (Ioo_subset_Ioc_self hd)) (hl.mono_measure (dx_le le_rfl hd.2.le))
  have h₂ := error_middle hd h (hl.mono_measure (dx_le hd.1.le le_rfl))
  have h₃ := error_right hd.1 h (hi.mono_measure (dx_le h.1.le le_rfl))
  rw [← dx_split (Ioc_subset_Icc_self h.right) hi, ← dx_split (Ioo_subset_Icc_self hd) hl]
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  have h4 := area_nn
  have h5 := le_mul_of_one_le_right (by positivity : 0 ≤ 96 + 4/b^2*area)
    (h.2 _ (Ioo_subset_Ioc_self hd)).k1
  simp only [div_eq_mul_inv] at h5 ⊢
  linarith

theorem error_norm (h : Zone b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo 0 b, InV (test δ) →
      ‖inX (test δ) - inX (band δ b ψ)‖ ≤ C * √(K δ) := by
  have ha := area_nn
  refine ⟨√(106 + 4/b^2*area), by positivity, fun δ hd hv => ?_⟩
  have hb := band_lp hd.1 h.right.2 ψ_cts
  have hk := (h.2 _ (Ioo_subset_Ioc_self hd)).kp
  have he : inX (test δ - band δ b ψ) = inX (test δ) - inX (band δ b ψ) :=
    square_sub hv.memX hb
  rw [← he, ← sq_le_sq₀ (norm_nonneg _) (by positivity), inX_norm_sq (hv.memX.sub hb),
    mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk.le]
  exact error_total hd h hv

end ThinFilm.LogTest
