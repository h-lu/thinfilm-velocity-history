module

public import Solution.Domain.Algebra

/-! Quantitative local estimates for the fourth derivative, and for
integrals based at the right endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b z M : ℝ} {f p y : Profile} {μ : Measure ℝ}

theorem square_sub (hf : MemLp f 2 μ) (hp : MemLp p 2 μ) :
    squareClass μ (f-p) = squareClass μ f - squareClass μ p := by
  rw [square_eq (hf.sub hp), square_eq hf, square_eq hp]
  exact hf.toLp_sub hp

theorem square_mul_bound (hf : MemLp f 2 μ) (hp : MemLp p ∞ μ)
    (hm : 0 ≤ M) (h : ∀ᵐ z ∂μ, ‖p z‖ ≤ M) :
    ‖squareClass μ (f*p)‖ ≤ M * ‖squareClass μ f‖ := by
  apply square_norm_le (hf.mul hp) (by positivity)
  rw [mul_pow, square_norm_sq hf, ← integral_const_mul]
  have hfp : MemLp (f*p) 2 μ := hf.mul hp
  apply integral_mono_ae hfp.norm.integrable_sq (hf.norm.integrable_sq.const_mul _)
  filter_upwards [h] with x hx
  rw [Pi.mul_apply, norm_mul, mul_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

theorem square_sup (hf : MemLp f 2 (dx a b)) (hab : a ≤ b) (hm : 0 ≤ M)
    (h : ∀ z ∈ Icc a b, ‖f z‖ ≤ M) :
    ‖squareClass (dx a b) f‖ ≤ √(b-a) * M := by
  apply square_norm_le hf (by positivity)
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
  have he := integral_mono_ae hf.norm.integrable_sq (integrable_const (M^2))
    ((dx_ae a b).mono fun z hz => pow_le_pow_left₀ (norm_nonneg _) (h z (Ioo_subset_Icc_self hz)) 2)
  rwa [integral_const, smul_eq_mul, dx_real hab] at he

theorem prim_right_bound (hf : MemLp f 2 (dx a b)) (hz : z ∈ Icc a b) :
    ‖primitive b f z‖ ≤ √(b-a) * ‖squareClass (dx a b) f‖ := by
  have hμ := dx_le hz.1 (le_refl b)
  have h := primitive_bound (right_mem_Icc.mpr hz.2) (hf.mono_measure hμ)
  rw [primitive, intervalIntegral.integral_symm, norm_neg]
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left hz.1 _)) (square_mono hf hμ)
    (norm_nonneg _) (Real.sqrt_nonneg _))

theorem prim_right_lp (hab : a ≤ b) (hf : MemLp f 2 (dx a b)) :
    MemLp (primitive b f) 2 (dx a b) :=
  (HOne.antideriv_right hab hf).lp hab

theorem prim_right_norm (hab : a ≤ b) (hf : MemLp f 2 (dx a b)) :
    ‖squareClass (dx a b) (primitive b f)‖ ≤ (b-a) * ‖squareClass (dx a b) f‖ := by
  have h := square_sup (prim_right_lp hab hf) hab (by positivity)
    (fun _ hz => prim_right_bound hf hz)
  rwa [← mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr hab)] at h

theorem bend_right_bound (hf : MemLp f 2 (dx a b)) (hz : z ∈ Icc a b) :
    ‖bend b f z‖ ≤ √(b-a) * ((b-a) * ‖squareClass (dx a b) f‖) := by
  have hab := hz.1.trans hz.2
  exact (prim_right_bound (prim_right_lp hab hf) hz).trans
    (mul_le_mul_of_nonneg_left (prim_right_norm hab hf) (Real.sqrt_nonneg _))

theorem bend_right_norm (hab : a ≤ b) (hf : MemLp f 2 (dx a b)) :
    ‖squareClass (dx a b) (bend b f)‖ ≤ (b-a)^2 * ‖squareClass (dx a b) f‖ := by
  rw [sq, mul_assoc]
  exact (prim_right_norm hab (prim_right_lp hab hf)).trans
    (mul_le_mul_of_nonneg_left (prim_right_norm hab hf) (sub_nonneg.mpr hab))

theorem InV.slope_sup (hy : InV y) (hz : z ∈ Icc 0 R) :
    ‖dz 1 y z‖ ≤ √R * ‖second y‖ :=
  (hy.slope_bound hz).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hz.2) (norm_nonneg _))

theorem InV.slope_norm (hy : InV y) :
    ‖squareClass (dx 0 R) (dz 1 y)‖ ≤ R * ‖second y‖ := by
  have h := square_sup hy.slope_mem length_pos.le (by positivity)
    (fun _ hz => hy.slope_sup hz)
  rwa [sub_zero, ← mul_assoc, Real.mul_self_sqrt length_pos.le] at h

theorem fourth_bound (ha : a ∈ Ioo 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y →
      ‖squareClass (dx a R) (fourthRhs y (B y))‖ ≤ C * ‖B y‖ := by
  let w := fun z => ((H z : ℂ)^3)⁻¹
  have hc : ContinuousOn w (Icc a R) := wave_inv_cube_cts.mono (Icc_subset_Ioc ha.1 le_rfl)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hc',hb⟩ := X_flat_bound
  have hR := length_pos
  refine ⟨max M 1 * (C + 2 * (R * ‖weakInverse‖)), by positivity, fun y hy => ?_⟩
  let u : Profile := (B y : Profile) - (2 : ℂ) • dz 1 y
  have hf := X_flat (Lp.memLp (B y))
  have hu : MemLp u 2 (dx 0 R) := hf.sub (hy.1.slope_mem.const_smul (2:ℂ))
  have he : fourthRhs y (B y) = u * w := by
    ext1 z
    simp only [fourthRhs, u, w, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [he, mul_assoc]
  have hm' : ∀ᵐ z ∂dx a R, ‖w z‖ ≤ max M 1 :=
    (dx_ae _ _).mono fun z hz => (hm z (Ioo_subset_Icc_self hz)).trans (le_max_left ..)
  have hμ := dx_le ha.1.le (le_refl R)
  refine (square_mul_bound (hu.mono_measure hμ) (memLp_infty_cts hc) (by positivity) hm').trans ?_
  refine mul_le_mul_of_nonneg_left ((square_mono hu hμ).trans ?_) (by positivity)
  unfold u
  rw [square_sub hf (hy.1.slope_mem.const_smul _), square_smul _ hy.1.slope_mem]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_ofNat, add_mul, mul_assoc 2, mul_assoc R]
  have hx := hb _ (Lp.memLp (B y))
  rw [inX_repr] at hx
  exact add_le_add hx (mul_le_mul_of_nonneg_left
    (hy.1.slope_norm.trans (mul_le_mul_of_nonneg_left hy.bound hR.le)) (by norm_num))

end ThinFilm
