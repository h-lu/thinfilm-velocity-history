module

public import Solution.Lift.Polynomial

/-! The actual four coefficients. The first component a of y is λ−1
and its second component is BW. The correction ρ includes the cutoff
error away from zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Lift
open Modes Airy ContinuousLinearMap

variable {p : Setting} {z : ℝ}

def linear (p : Setting) : Data →L[ℂ] X :=
  (fst ℂ ℂ X).smulRight (inX (residual p)) + snd ℂ ℂ X

def scalar : Data →L[ℂ] X →L[ℂ] X := (lsmul ℂ ℂ).comp (fst ℂ ℂ X)

def quadratic (hp : p.Valid) : Data →L[ℂ] Data →L[ℂ] X :=
  let A := (amp_mul hp).act
  ((compL ℂ Data X X).flip (A.flip (inX factor))).comp A

def poly (hp : p.Valid) : FluxPolynomial Data X :=
  let M := scalar + (ratio_mul hp).act
  ⟨linear p, M, scalar + (2:ℂ) • M, quadratic hp⟩

def mult (p : Setting) (y : Data) (z : ℝ) : ℂ := y.1 + ratio p y z
def scale (p : Setting) (y : Data) (z : ℝ) : ℂ := 1 + mult p y z

theorem linear_eq (p : Setting) (y : Data) :
    linear p y = y.1 • inX (residual p) + y.2 := rfl

theorem quadratic_rep (hp : p.Valid) (x y : Data) :
    Represents ((poly hp).P x y) (fun z => wave z * ratio p x z * ratio p y z) := by
  have h := amp_mul hp
  apply (h.action x (h.action y (Represents.of_mem factor_mem))).congr
  filter_upwards [dx_ae 0 R] with z hz
  have hw := wave_ne (Ioo_subset_Ioc_self hz)
  have hn : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.1.ne'
  simp only [Pi.mul_apply, factor, amp, ratio]
  field_simp

variable {u : X} {f : Profile}

theorem mult_rep (hp : p.Valid) (y : Data) (h : Represents u f) :
    Represents ((poly hp).M y u) (fun z => mult p y z * f z) := by
  apply ((h.smul y.1).add ((ratio_mul hp).action y h)).congr
  filter_upwards with z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mult]
  ring

theorem shift_rep (hp : p.Valid) (y : Data) {g : Data → X} (h : Represents (g y) f) :
    Represents ((poly hp).shift g y) (fun z => scale p y z * f z) := by
  apply (h.add (mult_rep hp y h)).congr
  filter_upwards with z
  simp [scale,add_mul]

theorem cross_rep (hp : p.Valid) (y : Data) :
    Represents ((poly hp).cross y) (fun z =>
      wave z * ratio p y z ^ 2 * (3 * (1 + y.1) + 2 * ratio p y z)) := by
  have h := quadratic_rep hp y y
  apply ((h.smul 3).add ((h.smul y.1).add ((mult_rep hp y h).smul 2))).congr
  filter_upwards with z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mult]
  ring

theorem total_rep (hp : p.Valid) (y : Data) (hf : Represents y.2 f) :
    Represents ((poly hp).total y) (fun z =>
      scale p y z ^ 3 * (y.1 * residual p z + f z) -
        wave z * ratio p y z ^ 2 * scale p y z * (3 * (1 + y.1) + 2 * ratio p y z)) := by
  have hl : Represents ((poly hp).L y) (y.1 • residual p + f) :=
    ((Represents.of_mem (residual_mem hp)).smul y.1).add hf
  apply ((shift_rep hp y (shift_rep hp y (shift_rep hp y hl))).sub
    (shift_rep hp y (cross_rep hp y))).congr
  filter_upwards with z
  simp only [Pi.sub_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mult_bound (hp : p.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Data) z, z ∈ Ioc 0 R → ‖mult p y z‖ ≤ C * ‖y‖ := by
  obtain ⟨M,hM,h⟩ := (ratio_mul hp).bound
  refine ⟨1+M,by positivity, fun y z hz => (norm_add_le ..).trans ?_⟩
  rw [add_mul,one_mul]
  exact add_le_add (norm_fst_le y) (h y z hz)

end ThinFilm.Lift
