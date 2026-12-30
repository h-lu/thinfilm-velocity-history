module

public import Solution.Holomorphic.Estimate

/-! Factorially normalized Taylor terms. The radius R / exp(1)
is common to the whole approximating family. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal

namespace ThinFilm.Holomorphic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {C R : ℝ} {f g : E → F}

def terms (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

theorem terms_one (f : E → F) (x v : E) :
    terms f x 1 (fun _ => v) = fderiv ℂ f x v := by simp [terms]

variable [CompleteSpace F]

theorem terms_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (n : ℕ) :
    terms (f-g) x n = terms f x n - terms g x n := by
  simp only [terms,iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt,smul_sub]

theorem coefficient_bound (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall x R))
    (hc : ∀ y ∈ closedBall x R, ‖f y‖ ≤ C) (n : ℕ) :
    ‖terms f x n‖ * (R / Real.exp 1)^n ≤ C := by
  rw [terms,norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using hc x (mem_closedBall_self hR.le)
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc' := (norm_nonneg _).trans (hc x (mem_closedBall_self hR.le))
  have hs : (n:ℝ)*(R/n) = R := mul_div_cancel₀ _ hn'.ne'
  have hd := nested (x := x) (f := f) (C := C) (div_pos hR hn') n
    (by rwa [hs]) (by rwa [hs])
  have he := Real.pow_div_factorial_le_exp n hn'.le n
  rw [← Real.exp_one_pow] at he
  calc
    _ ≤ ((n.factorial:ℝ)⁻¹ * (C/(R/n)^n)) * (R/Real.exp 1)^n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = C * ((n:ℝ)^n/n.factorial) / (Real.exp 1)^n := by
      rw [div_pow,div_pow]
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left he hc')

theorem cauchy_terms {ι : Type} {l : Filter ι} [l.NeBot] {φ : ι → E → F}
    (hR : 0 < R) (ha : ∀ i, AnalyticOnNhd ℂ (φ i) (closedBall x R))
    (hu : TendstoUniformlyOn φ f l (closedBall x R)) (n : ℕ) :
    Cauchy (map (fun i => terms (φ i) x n) l) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  let δ := ε * (R/Real.exp 1)^n / 3
  have hd : 0 < δ := by unfold δ; positivity
  have he := Metric.tendstoUniformlyOn_iff.mp hu _ hd
  refine ⟨(fun i => terms (φ i) x n) '' {i | ∀ y ∈ closedBall x R, dist (f y) (φ i y) < δ},
    image_mem_map he,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  have hx := mem_closedBall_self (x := x) hR.le
  rw [dist_eq_norm,← terms_sub (ha i _ hx) (ha j _ hx)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (R/Real.exp 1)^n)
  apply (coefficient_bound (C := δ+δ) hR ((ha i).sub (ha j)) _ n).trans_lt
  · unfold δ at *
    linarith
  intro y hy
  rw [Pi.sub_apply,← dist_eq_norm]
  exact (dist_triangle _ (f y) _).trans (add_le_add ((dist_comm ..).trans_le (hi y hy).le)
    (hj y hy).le)

end ThinFilm.Holomorphic
