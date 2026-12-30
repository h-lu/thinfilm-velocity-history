module

public import Solution.Time.Forward

/-! Integrate the solution for the differentiated forcing. The resulting
profile is always selected by the actual elliptic inverse. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Parabolic
open Schauder
variable {p : Setting} {f : ℝ → X} {t : ℝ}

def velocity (p : Setting) (f : ℝ → X) := full (derivWithin f p.w.times)
def state (p : Setting) (f : ℝ → X) := primitive 0 (velocity p f)
def build (p : Setting) (f : ℝ → X) (t : ℝ) := solve (state p f t)
def pack : X →L[ℂ] X × X := inverseX.prod (ContinuousLinearMap.id ℂ X)

@[simp] theorem B_build (p : Setting) (f : ℝ → X) : Bw (build p f) = state p f :=
  funext fun _ => solve_B _

theorem graph_eq (p : Setting) (f : ℝ → X) :
    graph (build p f) = fun t => pack (state p f t) :=
  funext fun _ => Prod.ext rfl (solve_B _)

theorem pivot_build (p : Setting) (f : ℝ → X) :
    pivot (build p f) = fun t => inverseX (state p f t) := rfl

def inverseCost (p : Setting) :=
  (1+p.w.τ) * ((1+p.w.τ^p.α) * regularCost p.α)

variable (hp : p.Valid)
include hp

theorem inv_good : 0 < inverseCost p := by
  have ht := hp.1.tau
  have ha := cost_good hp.2.1
  unfold inverseCost
  positivity

variable (hf : InG₀ p f)
include hf

theorem vel_holder :
    HolderPath 0 p.α p.w.times (velocity p f) ∧
    ‖jet 0 p.α p.w.times (velocity p f)‖ ≤
      (1+p.w.τ^p.α) * (regularCost p.α*‖jet 1 p.α p.w.times f‖) := by
  have hd := hf.1.step hp.ud
  have he := full_holder hd.1 hp.2.1 hf.2.2 hp.1.tau.le
  have ht := hp.1.tau
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd.2 (cost_good hp.2.1).le) (by positivity))⟩

theorem state_holder :
    HolderPath 1 p.α p.w.times (state p f) ∧
    ‖jet 1 p.α p.w.times (state p f)‖ ≤ inverseCost p * ‖jet 1 p.α p.w.times f‖ := by
  have hv := vel_holder hp hf
  have he := hv.1.integrate hp.1.tau
  have ht := hp.1.tau
  exact ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_left hv.2
    (by positivity : 0 ≤ 1+p.w.τ)).trans_eq (by unfold inverseCost; ring))⟩

theorem velocity_eq (ht : t ∈ p.w.times) :
    inverseX (velocity p f t) = f t - state p f t := by
  have hd := (hf.1.step hp.ud).1
  have hi := integral_identity hd hp.2.1 hf.2.2 ht
  have hJ : Icc 0 t ⊆ p.w.times := Icc_subset_Icc_right ht.2
  have ha := (hd.1.continuousOn.mono hJ).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hb := ((vel_holder hp hf).1.1.continuousOn.mono hJ).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hf.1.1.continuousOn.mono hJ) (fun r hr =>
      (hf.1.has le_rfl (hJ (Ioo_subset_Icc_self hr))).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hr) (Ioo_subset_Icc_self.trans hJ))) ha
  change primitive 0 (derivWithin f p.w.times - velocity p f) t = _ at hi
  simp only [primitive,Pi.sub_apply] at hi
  rw [intervalIntegral.integral_sub ha hb,hc,hf.2.1,sub_zero] at hi
  exact hi.symm

theorem state_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (state p f) (velocity p f t) p.w.times t :=
  primitive_deriv (vel_holder hp hf).1.1.continuousOn ht

theorem pivot_d (ht : t ∈ p.w.times) :
    HasDerivWithinAt (pivot (build p f)) ((f - state p f) t) p.w.times t := by
  rw [pivot_build,Pi.sub_apply,← velocity_eq hp hf ht]
  exact clm_dw inverseX (state_d hp hf ht)

theorem law : EqOn (parabolic p (build p f)) f p.w.times := by
  intro t ht
  rw [parabolic,(pivot_d hp hf ht).derivWithin (hp.ud _ ht),Pi.sub_apply,
    show B (build p f t) = _ from solve_B (state p f t),sub_add_cancel]

end ThinFilm.Parabolic
