module

public import Solution.Space.Improper

/-! The L² Hardy inequality for an antiderivative with zero left trace.
We apply it to the norm of a curvature, to majorize both derivatives
appearing in the drift pairing. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

def average (f : ℝ → ℝ) (z : ℝ) := primitive 0 f z / z

namespace Hardy

variable {f : ℝ → ℝ} {b c : ℝ}

def boundary (f : ℝ → ℝ) (z : ℝ) := z⁻¹ * (primitive 0 f z * primitive 0 f z)

theorem nonneg (f : ℝ → ℝ) (hc : 0 ≤ c) : 0 ≤ boundary f c :=
  mul_nonneg (inv_nonneg.mpr hc) (mul_self_nonneg _)

theorem left_cost (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    boundary f c ≤ ∫ x, (f x)^2 ∂dx 0 c := by
  have hi := hf.mono_measure (dx_le (le_refl 0) hc.2.le)
  have he := primitive_bound (right_mem_Icc.mpr hc.1.le) hi
  have h := pow_le_pow_left₀ (norm_nonneg _) he 2
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hc.1.le,
    square_norm_sq hi] at h
  rw [boundary, inv_mul_le_iff₀ hc.1, ← sq]
  simpa only [Real.norm_eq_abs, sq_abs] using h

theorem continuous (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    ContinuousOn (average f) (Icc c b) := by
  have hi := prim_continuous (hc.1.trans hc.2).le (hf.integrable (by norm_num))
  exact (hi.mono (Icc_subset_Icc hc.1.le le_rfl)).div continuousOn_id
    (fun _ hx => (hc.1.trans_le hx.1).ne')

theorem ac (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    AbsolutelyContinuousOnInterval (boundary f) c b := by
  have h := hc.1.trans hc.2
  have hp : AbsolutelyContinuousOnInterval (primitive 0 f) c b := by
    apply ((memLp_interval h.le hf).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).mono
    rw [uIcc_of_le hc.2.le, uIcc_of_le h.le]
    exact Icc_subset_Icc hc.1.le le_rfl
  have hi : ContDiffOn ℝ 1 (fun z : ℝ => z⁻¹) (uIcc c b) := by
    rw [uIcc_of_le hc.2.le]
    exact contDiffOn_id.inv fun _ hx => (hc.1.trans_le hx.1).ne'
  exact hi.absolutelyContinuousOnInterval.mul (hp.mul hp)

private theorem pointwise {z p u : ℝ} (hz : 0 < z) :
    (p/z)^2 ≤ 4*u^2 - 2 * ((-1/z^2) * (p*p) + z⁻¹ * (u*p + p*u)) := by
  field_simp
  nlinarith [sq_nonneg (2*u*z - p)]

theorem ae_ineq (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    ∀ᵐ z ∂dx c b, (average f z)^2 ≤ 4 * f z ^ 2 - 2 * deriv (boundary f) z := by
  have hb := hc.1.trans hc.2
  have hp : ∀ᵐ z ∂dx 0 b, HasDerivAt (primitive 0 f) (f z) z :=
    (dx_ae_iff hb.le).mpr ((memLp_interval hb.le hf).ae_hasDerivAt_integral.mono
      fun _ h hz => h hz 0 (by simp))
  filter_upwards [dx_ae c b, hp.filter_mono (ae_mono (dx_le hc.1.le le_rfl))] with z hz hd
  have hz' := hc.1.trans hz.1
  have hd' := ((hasDerivAt_id' z).inv hz'.ne').mul (hd.mul hd)
  exact (pointwise (p := primitive 0 f z) (u := f z) hz').trans_eq
    (congrArg (fun d => 4 * f z ^ 2 - 2 * d) hd'.deriv.symm)

theorem local_sq (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    Integrable (fun x => average f x ^ 2) (dx c b) :=
  (memLp_cts (continuous hf hc)).integrable_sq

theorem truncated (hf : MemLp f 2 (dx 0 b)) (hc : c ∈ Ioo 0 b) :
    (∫ x, average f x ^ 2 ∂dx c b) ≤ 4 * ∫ x, f x ^ 2 ∂dx 0 b := by
  have h := ac hf hc
  have hi : Integrable (deriv (boundary f)) (dx c b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2.le).mp h.intervalIntegrable_deriv
  have hI := h.integral_deriv_eq_sub
  rw [integral_dx hc.2.le] at hI
  have hj := hf.integrable_sq.mono_measure (dx_le hc.1.le (le_refl b))
  have he := integral_mono_ae (local_sq hf hc)
    ((hj.const_mul 4).sub (hi.const_mul 2)) (ae_ineq hf hc)
  change _ ≤ ∫ x, 4 * f x ^ 2 - 2 * deriv (boundary f) x ∂dx c b at he
  simp only [integral_sub (hj.const_mul 4) (hi.const_mul 2), integral_const_mul, hI] at he
  rw [← dx_split (Ioo_subset_Icc_self hc) hf.integrable_sq]
  linarith [left_cost hf hc, nonneg f hc.1.le, nonneg f (hc.1.trans hc.2).le]

end Hardy

theorem hardy {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf : MemLp f 2 (dx 0 b)) :
    MemLp (average f) 2 (dx 0 b) ∧
      ‖squareClass (dx 0 b) (average f)‖ ≤ 2 * ‖squareClass (dx 0 b) f‖ := by
  have h := (Ioo_mem_nhdsGT hb : Ioo 0 b ∈ 𝓝[>] 0)
  have hu : ∀ᶠ c in 𝓝[>] 0, (∫ x, average f x ^ 2 ∂dx c b) ≤ 4 * ∫ x, f x ^ 2 ∂dx 0 b :=
    eventually_of_mem h fun _ hc => Hardy.truncated hf hc
  have hi := dx_bounded hb (fun _ => Hardy.local_sq hf) (fun _ _ => sq_nonneg _) hu
  have hm : MemLp (average f) 2 (dx 0 b) := by
    have hc : ContinuousOn (average f) (Ioo 0 b) :=
      ((prim_continuous hb.le (hf.integrable (by norm_num))).mono Ioo_subset_Icc_self).div
        continuousOn_id fun _ hx => hx.1.ne'
    exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Ioo)).mpr hi
  refine ⟨hm, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), square_norm_sq hm, mul_pow,
    square_norm_sq hf]
  simpa only [Real.norm_eq_abs, sq_abs, show (2:ℝ)^2 = 4 by norm_num] using
    (le_of_tendsto (dx_limit hb hi) hu)

end ThinFilm
