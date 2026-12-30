module

public import Solution.Sampling.Terminal

/-! Differentiate the realized data identity along each line of prescribed
moments. Its sample coordinates are derivatives of the physical trace. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Chart
open Modes Implicit

variable {p : Setting} {hp : p.Valid} {b : ℝ} {D : Finset ℝ} (C : Chart hp b D)

theorem forward_inv (hb : Zone b) (hD : Delays p.w D) {y : Data D} (hy : y ∈ C.e.target) :
    C.family.forward hp b (C.e.symm y) = y :=
  (C.family.forward_eq hp hb hD (C.small hy).2).trans (C.data_eq hy)

variable (a : Data D)

def coefficients (σ : ℝ) := C.e.symm (σ • a)
def direction := fderiv ℝ C.e.symm 0 a

theorem coeff_zero : C.coefficients a 0 = 0 := by
  rw [coefficients,zero_smul,C.inv_zero]

theorem line_d : HasDerivAt (fun σ : ℝ => σ • a) a 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a

theorem line_mem : ∀ᶠ σ : ℝ in 𝓝 0, σ • a ∈ C.e.target :=
  (line_d a).continuousAt.tendsto.eventually (C.e.open_target.eventually_mem
    (by rw [zero_smul]; exact C.tgt))

theorem coefficients_d : HasDerivAt (C.coefficients a) (C.direction a) 0 := by
  have hi : HasFDerivAt C.e.symm (fderiv ℝ C.e.symm 0) ((0:ℝ) • a) := by
    rw [zero_smul]
    exact (C.inverse 0 C.tgt).differentiableAt.hasFDerivAt
  exact hi.comp_hasDerivAt 0 (line_d a)

theorem right_inv (hb : Zone b) (hD : Delays p.w D) :
    C.family.jac hp b (C.direction a) = a := by
  have hf : HasFDerivAt (C.family.forward hp b) (C.family.jac hp b) (C.coefficients a 0) := by
    rw [C.coeff_zero]
    exact C.family.forward_deriv hp hb
  have hd := hf.comp_hasDerivAt 0 (C.coefficients_d a)
  apply hd.unique ((line_d a).congr_of_eventuallyEq ?_)
  filter_upwards [C.line_mem a] with σ hσ using C.forward_inv hb hD hσ

def variation := complexify (C.family.basis (C.direction a))

theorem linear_reading (hb : Zone b) (hD : Delays p.w D) (d : ↥D) :
    ((Edge.trace hp b).linear (C.variation a) (p.w.T + d.val)).re = a.2 d := by
  rw [variation,← Family.jac_eval,C.right_inv a hb hD]

theorem coordinate_d :
    HasDerivAt (fun σ : ℝ => C.coordinate (σ • a)) (control p (C.variation a)) 0 :=
  (C.family.coordinates hp).hasFDerivAt.comp_hasDerivAt 0 (C.coefficients_d a)

theorem terminal_d :
    HasDerivAt (fun σ : ℝ => Terminal.terminal hp (C.coordinate (σ • a)))
      (level 1 (inV (Edge.Z hp (C.variation a) p.w.T))) 0 := by
  have ht : HasFDerivAt (Terminal.terminal hp)
      (((Terminal.slope hp).comp (drive hp)).restrictScalars ℝ) (C.coordinate ((0:ℝ) • a)) := by
    rw [zero_smul,coordinate,C.inv_zero,C.family.coord_zero]
    exact Terminal.derivative hp
  have hd := ht.comp_hasDerivAt 0 (C.coordinate_d a)
  rw [Edge.Z,← Terminal.slope_eq]
  exact hd

end ThinFilm.Chart
