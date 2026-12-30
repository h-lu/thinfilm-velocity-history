module

public import Solution.Space.Primitive

/-! Square integrals in the normed coordinates of the statement. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b c d x : ℝ} {μ ν : Measure ℝ}

theorem dx_real (hab : a ≤ b) : (dx a b).real univ = b - a := by
  simp [dx, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem square_repr {F : Type} [NormedAddCommGroup F] (f : Lp F 2 μ) :
    squareClass μ (f : ℝ → F) = f := by
  rw [square_eq (Lp.memLp f)]
  exact Lp.ext (Lp.memLp f).coeFn_toLp

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : ℝ → F}

theorem square_norm_sq (h : MemLp f 2 μ) :
    ‖squareClass μ f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [square_ae h] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

theorem square_norm_norm (h : MemLp f 2 μ) :
    ‖squareClass μ (fun t => ‖f t‖)‖ = ‖squareClass μ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [square_norm_sq h.norm, square_norm_sq h, norm_norm]

theorem square_mono (h : MemLp f 2 μ) (hν : ν ≤ μ) :
    ‖squareClass ν f‖ ≤ ‖squareClass μ f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), square_norm_sq (h.mono_measure hν),
    square_norm_sq h]
  exact integral_mono_measure hν (.of_forall fun _ => sq_nonneg _) h.norm.integrable_sq

theorem square_norm_le {C : ℝ} (h : MemLp f 2 μ) (hC : 0 ≤ C)
    (he : (∫ z, ‖f z‖ ^ 2 ∂μ) ≤ C ^ 2) : ‖squareClass μ f‖ ≤ C := by
  rwa [← sq_le_sq₀ (norm_nonneg _) hC, square_norm_sq h]

theorem square_const [IsFiniteMeasure μ] (v : F) :
    ‖squareClass μ (fun _ => v)‖ = √(μ.real univ) * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [square_norm_sq (memLp_const _), integral_const, smul_eq_mul, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
end

theorem mul_integral_le {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, f z * g z ∂μ) ≤ ‖squareClass μ f‖ * ‖squareClass μ g‖ := by
  have he : (∫ z, f z * g z ∂μ) = inner ℝ (squareClass μ f) (squareClass μ g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [square_ae hf, square_ae hg] with z hz hz'
    rw [hz, hz', Real.inner_apply]
  rw [he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem square_inner {f g : Profile} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (squareClass μ f) (squareClass μ g) = ∫ z, g z * conj (f z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [square_ae hf, square_ae hg] with z hz hz'
  rw [hz, hz', RCLike.inner_apply]

section

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : ℝ → F}

theorem norm_primitive_le (ha : a ≤ x) (f : ℝ → F) :
    ‖primitive a f x‖ ≤ primitive a (fun z => ‖f z‖) x := by
  simp only [primitive, integral_dx ha]
  exact norm_integral_le_integral_norm _

theorem primitive_norm_bound (hx : x ∈ Icc a b) (h : MemLp f 2 (dx a b)) :
    primitive a (fun z => ‖f z‖) x ≤ √(x-a) * ‖squareClass (dx a b) f‖ := by
  have hμ := dx_le (le_refl a) hx.2
  rw [primitive, integral_dx hx.1]
  have hu := mul_integral_le (μ := dx a x) (memLp_const (1 : ℝ)) (h.norm.mono_measure hμ)
  simp only [one_mul, square_const, dx_real hx.1, norm_one, mul_one] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (square_mono h.norm hμ).trans_eq (square_norm_norm h)

theorem primitive_bound (hx : x ∈ Icc a b) (h : MemLp f 2 (dx a b)) :
    ‖primitive a f x‖ ≤ √(x-a) * ‖squareClass (dx a b) f‖ :=
  (norm_primitive_le hx.1 _).trans (primitive_norm_bound hx h)

theorem primitive_uniform_bound {C : ℝ} (hax : a ≤ x) (h : IntervalIntegrable f volume a x)
    (hb : ∀ z ∈ Icc a x, ‖f z‖ ≤ C) : ‖primitive a f x‖ ≤ (x-a) * C := by
  apply (norm_primitive_le hax f).trans
  rw [primitive, integral_dx hax]
  have hi : Integrable f (dx a x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h
  have hle := integral_mono_ae hi.norm (integrable_const C)
    ((dx_ae a x).mono fun z hz => hb z (Ioo_subset_Icc_self hz))
  rwa [integral_const, dx_real hax, smul_eq_mul] at hle

end

end ThinFilm
