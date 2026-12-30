module

public import Solution.Definitions

/-! Absolutely continuous representatives and antiderivatives on bounded
intervals. The endpoint extension in primitive_deriv follows the argument of
DRR.primitive with Mathlib's interval projection and Banach-valued data. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b c d : ℝ}

instance dxFinite (a b : ℝ) : IsFiniteMeasure (dx a b) := by
  unfold dx
  exact isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

theorem dx_le (hac : a ≤ c) (hdb : d ≤ b) : dx c d ≤ dx a b :=
  Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl

theorem dx_ae (a b : ℝ) : ∀ᵐ x ∂dx a b, x ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo

theorem dx_ae_iff {P : ℝ → Prop} (hab : a ≤ b) :
    (∀ᵐ x ∂dx a b, P x) ↔ ∀ᵐ x, x ∈ uIcc a b → P x := by
  rw [dx, Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Icc,
    uIcc_of_le hab]

section
variable {F : Type} [NormedAddCommGroup F] {f g : ℝ → F} {μ : Measure ℝ}

theorem square_eq (h : MemLp f 2 μ) : squareClass μ f = h.toLp f := by
  simp only [squareClass, h, dite_true]

theorem square_ae (h : MemLp f 2 μ) : (squareClass μ f : ℝ → F) =ᵐ[μ] f := by
  rw [square_eq h]
  exact h.coeFn_toLp

theorem square_congr (hf : MemLp f 2 μ) (hfg : f =ᵐ[μ] g) :
    squareClass μ f = squareClass μ g := by
  rw [square_eq hf, square_eq (hf.ae_eq hfg)]
  exact hf.toLp_congr _ hfg

theorem square_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    squareClass μ (f+g) = squareClass μ f + squareClass μ g := by
  rw [square_eq (hf.add hg), square_eq hf, square_eq hg]
  exact hf.toLp_add hg

theorem square_smul {𝕜 : Type} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (k : 𝕜) (hf : MemLp f 2 μ) : squareClass μ (k • f) = k • squareClass μ f := by
  rw [square_eq (hf.const_smul k), square_eq hf]
  exact hf.toLp_const_smul k

theorem memLp_cts (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (dx a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((dx_ae a b).mono fun x hx => hC x (Ioo_subset_Icc_self hx))

theorem memLp_interval (hab : a ≤ b) (hf : MemLp f 2 (dx a b)) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hf.integrable (by norm_num))

variable [NormedSpace ℝ F]

theorem integral_dx (hab : a ≤ b) (f : ℝ → F) :
    (∫ x in a..b, f x) = ∫ x, f x ∂dx a b := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rfl

def primitive (c : ℝ) (g : ℝ → F) (x : ℝ) := ∫ t in c..x, g t

@[simp] theorem primitive_self (a : ℝ) (g : ℝ → F) : primitive a g a = 0 :=
  intervalIntegral.integral_same

theorem primitive_congr (hf : f =ᵐ[dx a b] g) {x : ℝ} (hx : x ∈ Icc a b) :
    primitive a f x = primitive a g x := by
  rw [primitive, primitive, integral_dx hx.1, integral_dx hx.1]
  exact integral_congr_ae (hf.filter_mono (ae_mono (dx_le le_rfl hx.2)))

variable [CompleteSpace F]

theorem primitive_deriv (hg : ContinuousOn g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (primitive a g) (g x) (Icc a b) x := by
  have hab := hx.1.trans hx.2
  let u : ℝ → F := fun t => g (projIcc a b hab t)
  have hc : Continuous u :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_projIcc
  have he : EqOn u g (Icc a b) := by
    intro t ht
    simp only [u, projIcc_of_mem hab ht]
  have hi : EqOn (primitive a g) (primitive a u) (Icc a b) := by
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact he.symm.mono (Icc_subset_Icc le_rfl ht.2)
  have hd : HasDerivAt (primitive a u) (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_deriv (he hx)
  exact hd.hasDerivWithinAt.congr (fun _ hy => hi hy) (hi hx)

end

theorem prim_ac {g : Profile} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval (primitive a g) a b := by
  have h₁ : IntervalIntegrable (fun x => (g x).re) volume a b := ⟨hg.1.re,hg.2.re⟩
  have h₂ : IntervalIntegrable (fun x => (g x).im) volume a b := ⟨hg.1.im,hg.2.im⟩
  have u := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h₁.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have v := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h₂.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  apply (u.add (v.const_smul Complex.I)).congr
  rw [uIcc_of_le hab]
  intro x hx
  have hi : Integrable g (volume.restrict (Ioc a x)) :=
    hg.1.mono_set (Ioc_subset_Ioc le_rfl hx.2)
  change (↑(∫ t in a..x, (g t).re) : ℂ) + Complex.I * ↑(∫ t in a..x, (g t).im) =
    ∫ t in a..x, g t
  simp only [intervalIntegral.integral_of_le hx.1]
  rw [show (∫ t in Ioc a x, (g t).re) = (∫ t in Ioc a x, g t).re from integral_re hi,
    show (∫ t in Ioc a x, (g t).im) = (∫ t in Ioc a x, g t).im from integral_im hi,
    mul_comm Complex.I, Complex.re_add_im]

/-- The fundamental theorem for complex representatives with the specified
a.e. derivative. A singular continuous part would invalidate this step. -/
theorem ac_primitive {f g : Profile} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂dx a b, HasDerivAt f (g x) x) (hg : IntervalIntegrable g volume a b)
    {x : ℝ} (hx : x ∈ Icc a b) : f x = f a + primitive a g x := by
  have h := hf.sub (prim_ac hab hg)
  have h0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (f - primitive a g) 0 x := by
    filter_upwards [(dx_ae_iff hab).mp hd, hg.ae_hasDerivAt_integral] with t ht hi ht'
    exact ((ht ht').sub (hi ht' a (by simp))).congr_deriv (sub_self _)
  obtain ⟨C,hC⟩ := h.const_of_ae_hasDerivAt_zero h0
  have ha := hC a (by simp)
  have hx' := hC x (by rwa [uIcc_of_le hab])
  simp only [Pi.sub_apply, primitive_self, sub_zero] at ha hx'
  exact sub_eq_iff_eq_add.mp (hx'.trans ha.symm)

end ThinFilm
