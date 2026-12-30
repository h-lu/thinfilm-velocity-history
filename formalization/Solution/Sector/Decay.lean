module

public import Solution.Sector.Generator

/-! Real-part energy and exponential decay in the pivot. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Sector

theorem pivot_norm_sq_d {f : ℝ → X} {v : X} {t : ℝ} (hd : HasDerivAt f v t) :
    HasDerivAt (fun s => ‖f s‖^2) (2 * (inner ℂ (f t) v).re) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.inner ℂ hd)
  simp only [Function.comp_def,Complex.reCLM_apply,Complex.add_re,self_re,
    ← inner_conj_symm v (f t),Complex.conj_re] at h
  rw [two_mul]
  exact h

namespace Sector
variable {s t : ℝ}

def rate := (‖embedding‖^2+1)⁻¹
theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_bound (x : X) :
    rate * ‖inverseX x‖^2 ≤ (inner ℂ (inverseX x) x).re := by
  apply le_trans _ (inverse_coercive _)
  rw [rate,inv_mul_le_iff₀ (by positivity)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (embedding.le_opNorm (weakInverse x)) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

theorem decay_d (x : X) (ht : 0 < t) :
    ∃ r ≤ (0:ℝ), HasDerivAt (fun s => Real.exp (2*rate*s) * ‖S s x‖^2) r t := by
  have he := (((hasDerivAt_id' t).const_mul (2*rate)).exp).mul
    (pivot_norm_sq_d (S_apply_has ht x))
  refine ⟨_,?_,he⟩
  have hb := rate_bound (D t x)
  rw [← op_eval,SD ht] at hb
  rw [inner_neg_right,Complex.neg_re]
  linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (2*rate*t)).le]

theorem decay (ht : 0 ≤ t) : ‖S t‖ ≤ Real.exp (-rate*t) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  have ha : AntitoneOn (fun s => Real.exp (2*rate*s) * ‖S s x‖^2) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (Continuous.mul (by fun_prop) ((strong x).norm.pow _)).continuousOn
    · rw [interior_Ici]
      exact fun s hs => (decay_d x hs).choose_spec.2.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro s hs
    obtain ⟨r,hr,hd⟩ := decay_d x hs
    rw [hd.deriv]; exact hr
  have hb := ha (le_refl (0:ℝ)) ht ht
  dsimp only at hb
  rw [S_zero,one_apply_eq_self,mul_zero,Real.exp_zero,one_mul] at hb
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,sq (Real.exp _),← Real.exp_add,
    show -rate*t + -rate*t = -(2*rate*t) by ring,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact hb

end Sector
end ThinFilm
