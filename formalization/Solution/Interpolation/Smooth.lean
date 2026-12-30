module

public import Solution.History

/-! Smooth supported real histories give actual elements of the complex
Hölder control space, for every permitted exponent. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

theorem Window.Valid.setting {w : Window} (hw : w.Valid) : ∃ p : Setting, p.w = w ∧ p.Valid := by
  have hr := length_pos
  let f : ContDiffBump (0:ℝ) := ⟨R/4,R/2,by positivity,by linarith⟩
  refine ⟨⟨w,1/2,f⟩,rfl,hw,by constructor <;> norm_num,f.contDiff.contDiffOn,?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _
      f.rIn_pos)] with z hz using f.one_of_mem_closedBall hz
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (half_lt_self hr))] with z hz
  exact f.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hz.le.trans (le_abs_self _))

theorem Clock.smooth (c : Clock) {f : Profile} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    HolderPath n c.α c.J f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn (s := c.J))
    have hd : ContDiff ℝ ∞ (deriv f) := hf.iterate_deriv 1
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd.continuous.continuousOn (s := c.J))
    have hn : 0 ≤ D := (norm_nonneg _).trans (hD c.lo (left_mem_Icc.mpr c.span.le))
    have he := Real.rpow_nonneg (sub_nonneg.mpr c.span.le) (1-c.α)
    refine (Curve.bounds c (f := f) (C := max C (D*(c.hi-c.lo)^(1-c.α)))
      (le_max_of_le_right (by positivity)) (fun _ ht => (hC _ ht).trans (le_max_left ..)) ?_).1
    intro t ht s hs
    have h := (convex_Icc c.lo c.hi).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf.differentiable (by simp) x) hD hs ht
    rw [Real.norm_eq_abs] at h
    apply (h.trans (mul_le_mul_of_nonneg_left (c.width ht hs) hn)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  | succ n ih =>
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn (s := c.J))
    exact (HolderPath.next c.ud
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
      (ih (f := deriv f) (hf.iterate_deriv 1)) (le_max_left _ C)
      (fun _ ht => (hC _ ht).trans (le_max_right ..))).1

theorem SmoothInput.input {p : Setting} {u : ℝ → ℝ} (h : SmoothInput p.w u) (hp : p.Valid) :
    Input p (complexify u) :=
  ⟨(fullTime hp).smooth (Complex.ofRealCLM.contDiff.comp h.1) _,
    (tsupport_comp_subset Complex.ofReal_zero u).trans (h.2.2.trans Ioo_subset_Icc_self)⟩

end ThinFilm
