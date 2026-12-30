module

public import Solution.Space.Embedding

/-! Density in the singular pivot, by testing the orthogonal complement
with smooth functions supported inside the open film. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

theorem sobolev_of_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {n : ℕ} {y : ℝ → F} (hab : a < b) (h : ContDiffOn ℝ n y (Icc a b)) :
    Sobolev n a b y := by
  obtain ⟨hc,hd⟩ := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc hab)).mp h
  have hp (j : ℕ) (hj : j < n) (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (iteratedDerivWithin j y (Icc a b))
        (iteratedDerivWithin (j+1) y (Icc a b) x) (Icc a b) x := by
    rw [iteratedDerivWithin_succ]
    exact (hd j hj x hx).hasDerivWithinAt
  refine ⟨?_, fun j hj _ => hp j hj, ?_, fun j hj => memLp_cts (hc _ hj)⟩
  · intro j hj
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab.le, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab),
      ← iteratedDerivWithin_succ]
    exact ⟨hd _ hj, hc _ hj⟩
  · intro j hj
    filter_upwards [dx_ae a b] with x hx
    exact (hp j hj _ (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem test_inV {y : Profile} (hc : ContDiff ℝ ∞ y) (hs : tsupport y ⊆ Ioo 0 R) :
    InV y := by
  have h₀ : 0 ∉ tsupport y := fun h => (lt_irrefl _) (hs h).1
  have hR : R ∉ tsupport y := fun h => (lt_irrefl _) (hs h).2
  refine ⟨sobolev_of_smooth length_pos (hc.contDiffOn.of_le (by simp)),
    (notMem_tsupport_iff_eventuallyEq.mp h₀).eq_of_nhds, ?_,
    (notMem_tsupport_iff_eventuallyEq.mp hR).eq_of_nhds⟩
  rw [dz, iteratedDerivWithin_one]
  have hd := (hc.differentiable (by simp) 0).hasDerivAt
  rw [deriv_of_notMem_tsupport h₀] at hd
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc length_pos _
    (left_mem_Icc.mpr length_pos.le))

theorem wave_complex_cts : ContinuousOn (fun z => (H z : ℂ)) (Icc 0 R) :=
  Complex.continuous_ofReal.comp_continuousOn wave_continuous

theorem wave_complex_ne {z : ℝ} (hz : z ∈ Ioc 0 R) : (H z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (positive hz).ne'

theorem wave_inv_cube_cts :
    ContinuousOn (fun z => ((H z : ℂ) ^ 3)⁻¹) (Ioc 0 R) :=
  ((wave_complex_cts.mono Ioc_subset_Icc_self).pow 3).inv₀ fun _ hz =>
    pow_ne_zero _ (wave_complex_ne hz)

theorem zero_of_pairings (x : X) (h : ∀ y, InV y → inner ℂ (inX y) x = 0) :
    x = 0 := by
  let F : Profile := fun z => x z * ((H z : ℂ)^3)⁻¹
  have hi : IntegrableOn (x : Profile) (Ioo 0 R) :=
    (X_flat (Lp.memLp x)).integrable (by norm_num)
  have hl : LocallyIntegrableOn F (Ioo 0 R) :=
    hi.locallyIntegrableOn.mul_continuousOn
      (wave_inv_cube_cts.mono Ioo_subset_Ioc_self) isOpen_Ioo.isLocallyClosed
  have hf : ∀ᵐ z ∂dx 0 R, F z = 0 := by
    rw [dx, ae_restrict_iff' measurableSet_Ioo]
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro g hg _ hs
    let v : Profile := Complex.ofRealCLM ∘ g
    have hv : InV v := test_inV (Complex.ofRealCLM.contDiff.comp hg)
      ((tsupport_comp_subset (map_zero Complex.ofRealCLM) g).trans hs)
    have he := inX_inner hv.memX (Lp.memLp x)
    rw [inX_repr, h v hv] at he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R) (by
      intro t ht
      have h0 : g t = 0 := by
        by_contra h'
        exact ht (hs (subset_tsupport g h'))
      simp [h0])]
    apply Eq.trans _ he.symm
    apply integral_congr_ae
    filter_upwards with z
    change g z • (x z * ((H z : ℂ) ^ 3)⁻¹) =
      x z * conj (g z : ℂ) / (H z : ℂ)^3
    rw [Complex.real_smul, Complex.conj_ofReal, div_eq_mul_inv]
    ring
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 weight).symm
  filter_upwards [weight_ae, hf.filter_mono weight_dx.ae_le] with z hz hf'
  exact (mul_eq_zero.mp hf').resolve_right
    (inv_ne_zero (pow_ne_zero _ (wave_complex_ne (Ioo_subset_Ioc_self hz))))

theorem embedding_dense : Dense (LinearMap.range embedding.toLinearMap : Set X) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  exact zero_of_pairings x fun y hy => hx _ ⟨inV y, hy.embedding⟩

theorem pivot_dense : Dense (inX '' {y | InV y}) := by
  apply embedding_dense.mono
  rintro _ ⟨u, rfl⟩
  exact ⟨profileV u, profileV_in u, rfl⟩

end ThinFilm
