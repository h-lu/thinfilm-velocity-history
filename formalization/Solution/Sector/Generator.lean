module

public import Solution.Sector.Real

/-! Identify the generator in both directions on the weighted pivot. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] {f : ℝ → F} {x : F} {t : ℝ} {J : Set ℝ}

theorem clm_d (L : F →L[ℂ] G) (h : HasDerivAt f x t) :
    HasDerivAt (fun s => L (f s)) (L x) t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem clm_dw (L : F →L[ℂ] G) (h : HasDerivWithinAt f x J t) :
    HasDerivWithinAt (fun s => L (f s)) (L x) J t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] in
theorem restrict_d {g : ℂ → F} (h : HasDerivAt g x (t : ℂ)) :
    HasDerivAt (fun s : ℝ => g s) x t := by
  have h' := h.scomp t (h := ⇑Complex.ofRealCLM) Complex.ofRealCLM.hasDerivAt
  rw [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] at h'
  exact h'

end

namespace Sector
variable {t : ℝ}

theorem S_germ (ht : 0 < t) : S =ᶠ[𝓝 t] (fun s : ℝ => E s) := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact S_eq hs

theorem S_analytic : AnalyticOnNhd ℝ S (Ioi 0) := by
  intro t ht
  have he : AnalyticAt ℝ E (t : ℂ) := (analytic _ (real_mem ht)).restrictScalars
  exact (he.comp (Complex.ofRealCLM.analyticAt t)).congr (S_germ ht).symm

theorem S_has (ht : 0 < t) : HasDerivAt S (-D t) t := by
  rw [D,neg_neg]
  exact (restrict_d (has (real_mem ht))).congr_of_eventuallyEq (S_germ ht)

theorem S_apply_has (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => S s x) (-D t x) t :=
  clm_d (ContinuousLinearMap.apply ℂ X x) (S_has ht)

theorem strong (x : X) : Continuous (fun s => S s x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have he : (fun s => S s x) =ᶠ[𝓝 t] fun _ => x := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [S,ite_eq_right (not_lt.mpr (le_of_lt hs)),one_apply_eq_self]
    exact continuousAt_const.congr he.symm
  · simpa only [ContinuousAt,S_zero,one_apply_eq_self] using (strong_zero x)
  exact (S_apply_has ht x).continuousAt

theorem on_inverse (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => S s (inverseX x)) (-S t x) t := by
  have h := S_apply_has ht (inverseX x)
  rw [← op_eval,DS ht] at h
  exact h

theorem generator_lower (x : X) :
    HasDerivWithinAt (fun t => S t (inverseX x)) (-x) (Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun _ ht => (on_inverse ht x).differentiableAt.differentiableWithinAt)
    (strong _ |>.continuousAt.continuousWithinAt) self_mem_nhdsWithin
  apply ((strong_zero x).neg.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (on_inverse ht x).deriv.symm

theorem generated : Generated S := by
  refine ⟨S_zero,fun _ ht _ hs => S_add ht hs,fun x => (strong x).continuousOn,
    S_analytic,fun x v => ⟨?_,?_⟩⟩
  · intro h
    have hi : HasDerivWithinAt (fun t => S t (inverseX x)) (inverseX v) (Ici 0) 0 := by
      apply (clm_dw inverseX h).congr
      · exact fun t _ => congrArg (fun L : Op => L x) (S_comm t).symm.eq
      · exact congrArg (fun L : Op => L x) (S_comm 0).symm.eq
    have he := (hi.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      ((generator_lower x).derivWithin (uniqueDiffWithinAt_Ici _))
    exact ⟨solve (-v),solve_in _,by rw [solve_inX,map_neg,he,neg_neg],
      by rw [solve_B,neg_neg]⟩
  rintro ⟨y,hy,rfl,rfl⟩
  rw [← hy.inverse]
  exact generator_lower (B y)

end Sector
end ThinFilm
