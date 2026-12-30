module

public import Solution.Response.Reality

/-! A real analytic kernel on positive lags. Its derivative is computed
in V and hence tests BJ, not just a pointwise derivative in space. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Airy Modes

variable {t : ℝ} {ℓ : V →L[ℂ] ℂ}

theorem real_pair (hℓ : LinearTrace ℓ) {v : Profile} (hv : InV v)
    (h : mirror (inX v) = inX v) : (ℓ (inV v)).re = ℓ (inV v) := by
  apply Complex.conj_eq_iff_re.mp
  have he := hℓ.limit (solve_in (inX v)) hv (solve_B _)
  apply tendsto_nhds_unique (f := scaled (solve (inX v))) _ he
  apply ((Complex.continuous_conj.tendsto _).comp he).congr'
  filter_upwards [wet_eventually] with z hz
  have hm := mirror_solve (inX v)
  rw [h] at hm
  have hd := dz_congr 1 hm.symm (Ioo_subset_Icc_self hz)
  rw [dz_star] at hd
  simp only [Function.comp_apply,scaled,map_div₀,map_mul,map_pow,Complex.conj_ofReal,hd]

def observe (ℓ : V →L[ℂ] ℂ) := ℓ.comp weakInverse
def kernel (ℓ : V →L[ℂ] ℂ) (t : ℝ) := (observe ℓ (raised path t)).re
def response (ℓ : V →L[ℂ] ℂ) (t : ℝ) := -deriv (kernel ℓ) t

theorem kernel_value (hℓ : LinearTrace ℓ) (ht : 0 < t) :
    (kernel ℓ t : ℂ) = ℓ (inV (J t)) := by
  have hm : mirror (inX (J t)) = inX (J t) := by
    rw [J,(propagates.data ht).2.1,path_real ht]
  have he := real_pair hℓ (double ht).1.1 hm
  rw [J,propagates.inV_eq ht] at he ⊢
  exact he

theorem kernel_analytic (ℓ : V →L[ℂ] ℂ) : AnalyticOnNhd ℝ (kernel ℓ) (Ioi 0) := by
  intro t ht
  exact (Complex.reCLM.analyticAt _).comp
    (((observe ℓ).restrictScalars ℝ).analyticAt _ |>.comp (propagates.raise.analytic _ ht))

theorem response_value (hℓ : LinearTrace ℓ) (ht : 0 < t) :
    (response ℓ t : ℂ) = observe ℓ (raised (raised path) t) := by
  have hd := clm_d (observe ℓ) (propagates.raise.has ht)
  rw [map_neg] at hd
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((kernel_analytic ℓ t ht).differentiableAt.hasDerivAt)
  have he : Complex.ofRealCLM ∘ kernel ℓ =ᶠ[𝓝 t] fun s => observe ℓ (raised path s) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [Function.comp_apply,Complex.ofRealCLM_apply,kernel_value hℓ hs,J,propagates.inV_eq hs]
    rfl
  have hk := hd.unique (hr.congr_of_eventuallyEq he.symm)
  rw [response,Complex.ofReal_neg,← Complex.ofRealCLM_apply,← hk,neg_neg]

theorem kernel_data (hℓ : LinearTrace ℓ) : KernelData J ℓ (kernel ℓ) (response ℓ) :=
  ⟨⟨Sector.S,singular⟩,bound,hℓ,fun _ ht => kernel_value hℓ ht,kernel_analytic ℓ,
    fun t ht => ((kernel_analytic ℓ).deriv t ht).neg,fun _ _ => rfl⟩

end ThinFilm.Orbit
