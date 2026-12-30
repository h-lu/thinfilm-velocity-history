module

public import Solution.Film.Reality

/-! Real projection of a spatial chain. The top derivative is projected
only almost everywhere, as required by the frozen Sobolev convention. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.SpatialChain

variable {a b : ℝ} {f : ℝ → ℝ} {G : ℕ → Profile} {n j : ℕ} (h : SpatialChain n a b G)
  (hab : a < b) (h₀ : EqOn f (Complex.reCLM ∘ G 0) (Icc a b))
include h hab h₀

theorem re_eq (hj : j < n) :
    EqOn (iteratedDerivWithin j f (Icc a b)) (Complex.reCLM ∘ G j) (Icc a b) := by
  induction j with
  | zero => rwa [iteratedDerivWithin_zero]
  | succ j ih =>
    have he := ih (by omega)
    intro z hz
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt z (h.point hj hz)
    rw [iteratedDerivWithin_succ]
    exact (hd.congr he (he hz)).derivWithin (uniqueDiffOn_Icc hab _ hz)

theorem re_deriv (hj : j < n) :
    ∀ᵐ z ∂dx a b, HasDerivAt (iteratedDerivWithin j f (Icc a b))
      ((G (j+1) z).re) z := by
  filter_upwards [dx_ae a b,h.diff _ hj] with z hz hd
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hd).congr_of_eventuallyEq
  exact (h.re_eq hab h₀ hj).eventuallyEq_of_mem (Icc_mem_nhds hz.1 hz.2)

theorem re_ae (hj : j ≤ n) :
    iteratedDerivWithin j f (Icc a b) =ᵐ[dx a b] (Complex.reCLM ∘ G j) := by
  cases j with
  | zero =>
    rw [iteratedDerivWithin_zero]
    exact (dx_ae _ _).mono fun _ hz => h₀ (Ioo_subset_Icc_self hz)
  | succ j =>
    filter_upwards [dx_ae a b,h.re_deriv hab h₀ (show j < n from hj)] with z hz hd
    rw [iteratedDerivWithin_succ]
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self hz))

theorem re_lp (hj : j ≤ n) :
    MemLp (iteratedDerivWithin j f (Icc a b)) 2 (dx a b) :=
  (Complex.reCLM.comp_memLp' (h.lp hab.le hj)).ae_eq (h.re_ae hab h₀ hj).symm

theorem re_sobolev : Sobolev n a b f := by
  refine ⟨fun j hj => ?_,fun j hj hj' z hz => ?_,fun j hj => ?_,
    fun j hj => h.re_lp hab h₀ hj⟩
  · apply (Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (h.ac j hj)).congr
    rw [uIcc_of_le hab.le]
    exact (h.re_eq hab h₀ hj).symm
  · rw [h.re_eq hab h₀ hj' hz]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt z (h.point hj' hz)).congr
      (h.re_eq hab h₀ hj) (h.re_eq hab h₀ hj hz)
  filter_upwards [h.re_deriv hab h₀ hj,h.re_ae hab h₀ hj] with z hd he
  rw [he]
  exact hd

theorem re_jet (j : Fin (n+1)) :
    sobolevJet n a b f j = Complex.reCLM.compLpL 2 (dx a b) (squareClass (dx a b) (G j)) := by
  have hj := Nat.le_of_lt_succ j.isLt
  apply Lp.ext
  apply (square_ae (h.re_lp hab h₀ hj)).trans
  apply (h.re_ae hab h₀ hj).trans
  apply EventuallyEq.symm
  exact (Complex.reCLM.coeFn_compLpL _).trans
    ((square_ae (h.lp hab.le hj)).fun_comp Complex.reCLM)

end ThinFilm.SpatialChain
