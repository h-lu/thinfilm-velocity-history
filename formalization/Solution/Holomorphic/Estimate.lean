module

public import Mathlib

/-! Cauchy estimates on complex lines. Iteration uses n nested balls
of equal spacing for the n-th Fréchet derivative. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal

namespace ThinFilm.Holomorphic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {C r R : ℝ} {f : E → F}

theorem first (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hc : ∀ y ∈ closedBall x r, ‖f y‖ ≤ C) : ‖fderiv ℂ f x‖ ≤ C/r := by
  have hx := mem_closedBall_self (x := x) hr.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg ((norm_nonneg _).trans (hc _ hx)) hr.le)
  intro v hv
  let g := fun z : ℂ => x + z • v
  have hg (z : ℂ) : HasDerivAt g v z := by
    simpa [g] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hm : MapsTo g (closedBall 0 r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    simpa [mem_closedBall,g,dist_eq_norm,norm_smul,hv] using hz
  have hd : DifferentiableOn ℂ (f ∘ g) (closedBall 0 r) := fun z hz =>
    ((hf _ (hm hz)).differentiableAt.comp z (hg z).differentiableAt).differentiableWithinAt
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (Subset.refl _)) (fun _ hz => hc _ (hm (sphere_subset_closedBall hz)))
  have h₀ : g 0 = x := by simp [g]
  rw [((hf _ (h₀.symm ▸ hx : g 0 ∈ closedBall x r)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 (hg 0)).deriv,h₀] at he
  exact he

variable [CompleteSpace F]

theorem nested (hr : 0 < r) (n : ℕ) (hf : AnalyticOnNhd ℂ f (closedBall x (n*r)))
    (hc : ∀ y ∈ closedBall x (n*r), ‖f y‖ ≤ C) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ C/r^n := by
  induction n generalizing F C with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact hc _ (mem_closedBall_self (by simp))
  | succ n ih =>
    have hs : closedBall x (n*r) ⊆ closedBall x ((n.succ:ℝ)*r) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by simp) hr.le)
    rw [← norm_iteratedFDeriv_fderiv,pow_succ',← div_div]
    apply ih (hf.fderiv.mono hs)
    intro y hy
    have hb : closedBall y r ⊆ closedBall x ((n.succ:ℝ)*r) := by
      intro z hz
      rw [mem_closedBall,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (dist_triangle z y x).trans (add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy))
    exact first hr (hf.mono hb) (fun z hz => hc z (hb hz))

end ThinFilm.Holomorphic
