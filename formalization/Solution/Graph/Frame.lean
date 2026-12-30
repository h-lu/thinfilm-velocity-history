module

public import Solution.Graph.Evaluation

/-! Explicit coordinates in the fundamental system of §2.3.
The intermediate coordinates S, M, N remove the polynomial factors in z.
The final coefficients are A₁ = S-zM+z²N/2, A₂ = M-zN, A₃ = N. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

def wave (z : ℝ) : ℂ := H z
def slope (z : ℝ) : ℂ := (dz 1 H z : ℝ)
def curve (z : ℝ) : ℂ := (dz 2 H z : ℝ)
def coord (z : ℝ) : ℂ := z

def φ₁ := dz 1 H
def φ₂ (z : ℝ) := z * dz 1 H z - H z
def φ₃ (z : ℝ) := z ^ 2 / 2 * dz 1 H z - z * H z
def μ₁ (z : ℝ) := H z * (H z - z * dz 1 H z + z ^ 2 / 2 * dz 2 H z)
def μ₃ (z : ℝ) := H z * dz 2 H z

def rowS (h d e r p q : ℂ) := h*h*q - h*d*p + h*e*r
def rowM (h d e r p q : ℂ) := h*d*q - d*d*p + (d*e-h⁻¹)*r
def rowN (h d e r p q : ℂ) := h*e*q - (d*e+h⁻¹)*p + e*e*r

def S (y : Profile) (z : ℝ) :=
  rowS (wave z) (slope z) (curve z) (dz 1 y z) (dz 2 y z) (dz 3 y z)
def M (y : Profile) (z : ℝ) :=
  rowM (wave z) (slope z) (curve z) (dz 1 y z) (dz 2 y z) (dz 3 y z)
def N (y : Profile) (z : ℝ) :=
  rowN (wave z) (slope z) (curve z) (dz 1 y z) (dz 2 y z) (dz 3 y z)

def A₁ (y : Profile) (z : ℝ) :=
  S y z - coord z * M y z + (1/2 : ℂ) * (coord z * coord z) * N y z
def A₂ (y : Profile) (z : ℝ) := M y z - coord z * N y z
abbrev A₃ := N

variable {z : ℝ}

theorem reconstruct (y : Profile) (hz : z ∈ Ioc 0 R) :
    dz 1 y z = (φ₁ z : ℂ) * A₁ y z + (φ₂ z : ℂ) * A₂ y z + (φ₃ z : ℂ) * A₃ y z := by
  have hh : wave z ≠ 0 := wave_complex_ne hz
  have he : dz 1 y z = slope z * S y z - wave z * M y z := by
    unfold S M rowS rowM
    field_simp
    ring
  apply he.trans
  unfold φ₁ φ₂ φ₃ A₁ A₂ A₃ wave slope coord
  push_cast
  ring

theorem reconstruct_bound (y : Profile) (hz : z ∈ Ioc 0 R) :
    ‖dz 1 y z‖ ≤ |φ₁ z| * ‖A₁ y z‖ + |φ₂ z| * ‖A₂ y z‖ + |φ₃ z| * ‖A₃ y z‖ := by
  rw [reconstruct y hz]
  refine (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl |>.trans_eq ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]

def Smap (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ :=
  (wave z * wave z) • inverseJet 3 (by decide) z hz -
  (wave z * slope z) • inverseJet 2 (by decide) z hz +
  (wave z * curve z) • inverseJet 1 (by decide) z hz

def Mmap (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ :=
  (wave z * slope z) • inverseJet 3 (by decide) z hz -
  (slope z * slope z) • inverseJet 2 (by decide) z hz +
  (slope z * curve z - (wave z)⁻¹) • inverseJet 1 (by decide) z hz

def Nmap (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ :=
  (wave z * curve z) • inverseJet 3 (by decide) z hz -
  (slope z * curve z + (wave z)⁻¹) • inverseJet 2 (by decide) z hz +
  (curve z * curve z) • inverseJet 1 (by decide) z hz

def map₁ (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ :=
  Smap z hz - coord z • Mmap z hz + ((1/2 : ℂ) * (coord z * coord z)) • Nmap z hz
def map₂ (z : ℝ) (hz : z ∈ Ioc 0 R) : X →L[ℂ] ℂ :=
  Mmap z hz - coord z • Nmap z hz
abbrev map₃ := Nmap

variable {y : Profile}

theorem eval₁ (hy : InD y) (hz : z ∈ Ioc 0 R) : map₁ z hz (B y) = A₁ y z := by
  simp only [map₁, Smap, Mmap, Nmap, add_apply, sub_apply,
    smul_apply, hy.eval_jet, smul_eq_mul]
  rfl

theorem eval₂ (hy : InD y) (hz : z ∈ Ioc 0 R) : map₂ z hz (B y) = A₂ y z := by
  simp only [map₂, Mmap, Nmap, add_apply, sub_apply,
    smul_apply, hy.eval_jet, smul_eq_mul]
  rfl

theorem eval₃ (hy : InD y) (hz : z ∈ Ioc 0 R) : map₃ z hz (B y) = A₃ y z := by
  simp only [map₃, Nmap, add_apply, sub_apply,
    smul_apply, hy.eval_jet, smul_eq_mul]
  rfl

end ThinFilm.Modes
