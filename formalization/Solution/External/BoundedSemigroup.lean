module

public import Mathlib

/-!
Bounded semigroup block of openai/math, commit
231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0,
see references/openai-math/LICENSE.
Extracted from lean/OAI/Analysis/RCDHeat/ResolventFamily.lean.
We omit the RCD-specific parts, replace the import list, and expose
the definitions in a public module. All proofs below are from this source.
-/

@[expose] public section
namespace OAI
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal
namespace RegularPointCoordinates
open Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

 
noncomputable def expNeg (A : H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  NormedSpace.exp (t • (-A))

omit [CompleteSpace H] in
 theorem expNeg_zero (A : H →L[ℝ] H) : expNeg A 0 = 1 := by
  simp [expNeg]

 theorem expNeg_add (A : H →L[ℝ] H) (s t : ℝ) :
    expNeg A (s+t) = expNeg A s * expNeg A t := by
  simp only [expNeg, add_smul]
  let : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute (((Commute.refl (-A)).smul_left s).smul_right t)

 theorem expNeg_hasDerivAt (A : H →L[ℝ] H) (t : ℝ) :
    HasDerivAt (expNeg A) ((-A) * expNeg A t) t :=
  hasDerivAt_exp_smul_const' (-A) t

 theorem expNeg_apply_hasDerivAt (A : H →L[ℝ] H) (x : H) (t : ℝ) :
    HasDerivAt (fun s => expNeg A s x) (- A (expNeg A t x)) t := by
  simpa only [mul_apply_eq_comp, neg_apply, map_zero, add_zero] using
    (expNeg_hasDerivAt A t).clm_apply (hasDerivAt_const t x)

 theorem expNeg_norm_apply_le (A : H →L[ℝ] H)
    (hA : ∀ x : H, 0 ≤ inner ℝ x (A x)) (t : ℝ) (ht : 0 ≤ t) (x : H) :
    ‖expNeg A t x‖ ≤ ‖x‖ := by
  have hd (s : ℝ) := (expNeg_apply_hasDerivAt A x s).norm_sq
  have hm : Antitone (fun s : ℝ => ‖expNeg A s x‖ ^ 2) := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    simpa only [inner_neg_right, RCLike.re_to_real, mul_neg, neg_nonpos] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hA (expNeg A s x))
  have h := hm ht
  simp only [expNeg_zero, one_apply_eq_self] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

 theorem expNeg_norm_le (A : H →L[ℝ] H)
    (hA : ∀ x : H, 0 ≤ inner ℝ x (A x)) (t : ℝ) (ht : 0 ≤ t) :
    ‖expNeg A t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using expNeg_norm_apply_le A hA t ht x

omit [CompleteSpace H] in
 theorem commute_expNeg {A B : H →L[ℝ] H} (h : Commute A B) (s t : ℝ) :
    Commute (expNeg A s) (expNeg B t) := by
  exact (((h.neg_left.neg_right).smul_left s).smul_right t).exp

 theorem expNeg_difference_bound {A B : H →L[ℝ] H}
    (hA : ∀ x : H, 0 ≤ inner ℝ x (A x))
    (hB : ∀ x : H, 0 ≤ inner ℝ x (B x)) (hAB : Commute A B)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    ‖expNeg A t x - expNeg B t x‖ ≤ t * ‖(A-B) x‖ := by
  let F : ℝ → H := fun s => expNeg A (t-s) (expNeg B s x)
  have hd (s : ℝ) : HasDerivAt F
      (expNeg A (t-s) (expNeg B s ((A-B) x))) s := by
    have ha := (expNeg_hasDerivAt A (t-s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have hb := expNeg_apply_hasDerivAt B x s
    have hBA : Commute (expNeg B s) A :=
      ((hAB.symm.neg_left).smul_left s).exp_left
    have hAA : Commute A (expNeg A (t-s)) :=
      ((Commute.refl A).neg_right.smul_right (t-s)).exp_right
    have hBB : Commute B (expNeg B s) :=
      ((Commute.refl B).neg_right.smul_right s).exp_right
    have hAe (z : H) : A (expNeg A (t-s) z) = expNeg A (t-s) (A z) :=
      congrArg (fun C : H →L[ℝ] H => C z) hAA.eq
    have hBe (z : H) : A (expNeg B s z) = expNeg B s (A z) :=
      congrArg (fun C : H →L[ℝ] H => C z) hBA.symm.eq
    have hBBe (z : H) : B (expNeg B s z) = expNeg B s (B z) :=
      congrArg (fun C : H →L[ℝ] H => C z) hBB.eq
    convert ha.clm_apply hb using 1
    · rfl
    · simp only [sub_apply, map_sub, map_neg, mul_apply_eq_comp,
        neg_apply, zero_sub, one_smul, neg_smul, neg_neg]
      rw [hAe, hBe, hBBe]
      simp only [sub_eq_add_neg, Function.comp_apply]
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖expNeg A (t-s) (expNeg B s ((A-B) x))‖ ≤ ‖(A-B) x‖ := by
    intro s hs
    exact (expNeg_norm_apply_le A hA (t-s) (sub_nonneg.mpr hs.2.le) _).trans
      (expNeg_norm_apply_le B hB s hs.1 _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc (0 : ℝ) t) => (hd s).hasDerivWithinAt) hbound t ⟨ht, le_rfl⟩
  simpa only [F, sub_self, expNeg_zero, one_apply_eq_self,
    sub_zero, norm_sub_rev, mul_comm] using h

end RegularPointCoordinates

end OAI
