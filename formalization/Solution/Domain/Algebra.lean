module

public import Solution.FormDomain

/-! Operator algebra on genuine graph-domain representatives. All
statements comparing values of representatives are restricted to [0,R]. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {y v : Profile} {f g : X}

namespace Weak

theorem congr (hy : Weak y f) (he : EqOn y v (Icc 0 R)) : Weak v f := by
  rw [weak_iff (hy.1.congr he), ← hy.1.inV_congr he]
  exact (weak_iff hy.1).mp hy

theorem add (hy : Weak y f) (hv : Weak v g) : Weak (y+v) (f+g) := by
  rw [weak_iff (hy.1.add hv.1), hy.1.inV_add hv.1, map_add, map_add, (weak_iff hy.1).mp hy,
    (weak_iff hv.1).mp hv]

theorem smul (hy : Weak y f) (s : ℂ) : Weak (s • y) (s • f) := by
  rw [weak_iff (hy.1.smul s), hy.1.inV_smul, map_smul, map_smul, (weak_iff hy.1).mp hy]

theorem sub (hy : Weak y f) (hv : Weak v g) : Weak (y-v) (f-g) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using hy.add (hv.smul (-1))

theorem zero : Weak 0 0 := by
  simpa only [zero_smul] using (weak_solve 0).smul 0

end Weak

namespace InD

theorem congr (hy : InD y) (h : EqOn y v (Icc 0 R)) : InD v :=
  ((hy.weak rfl).congr h).strong.1

theorem B_congr (hy : InD y) (h : EqOn y v (Icc 0 R)) : B y = B v :=
  ((hy.weak rfl).congr h).strong.2.symm

theorem add (hy : InD y) (hv : InD v) : InD (y+v) :=
  ((hy.weak rfl).add (hv.weak rfl)).strong.1

theorem B_add (hy : InD y) (hv : InD v) : B (y+v) = B y + B v :=
  ((hy.weak rfl).add (hv.weak rfl)).strong.2

theorem smul (hy : InD y) (s : ℂ) : InD (s • y) :=
  ((hy.weak rfl).smul s).strong.1

theorem B_smul (hy : InD y) (s : ℂ) : B (s • y) = s • B y :=
  ((hy.weak rfl).smul s).strong.2

theorem sub (hy : InD y) (hv : InD v) : InD (y-v) :=
  ((hy.weak rfl).sub (hv.weak rfl)).strong.1

theorem B_sub (hy : InD y) (hv : InD v) : B (y-v) = B y - B v :=
  ((hy.weak rfl).sub (hv.weak rfl)).strong.2

theorem zero : InD 0 := Weak.zero.strong.1

theorem B_zero : B 0 = 0 := Weak.zero.strong.2

theorem memX (hy : InD y) : MemLp y 2 weight := hy.1.memX

end InD

def solve (f : X) : Profile := profileV (weakInverse f)
def inverseX : X →L[ℂ] X := embedding.comp weakInverse

theorem solve_in (f : X) : InD (solve f) := (weak_solve f).strong.1
@[simp] theorem solve_B (f : X) : B (solve f) = f := (weak_solve f).strong.2
theorem solve_inX (f : X) : inX (solve f) = inverseX f := rfl
theorem solve_add (f g : X) : EqOn (solve (f+g)) (solve f + solve g) (Icc 0 R) :=
  (weak_solve _).unique ((weak_solve f).add (weak_solve g))
theorem solve_smul (s : ℂ) (f : X) : EqOn (solve (s • f)) (s • solve f) (Icc 0 R) :=
  (weak_solve _).unique ((weak_solve f).smul s)

theorem InD.solve_eq (hy : InD y) : EqOn (solve (B y)) y (Icc 0 R) :=
  (solve_in _).unique hy (solve_B _)
theorem InD.inverse (hy : InD y) : inverseX (B y) = inX y :=
  inX_congr (solve_in _).memX ((dx_ae _ _).mono fun _ hx => hy.solve_eq (Ioo_subset_Icc_self hx))

theorem InD.inX_sub (hy : InD y) (hv : InD v) : inX (y-v) = inX y - inX v := by
  rw [← (hy.sub hv).inverse, hy.B_sub hv, map_sub, hy.inverse, hv.inverse]

theorem inverseX_injective : Function.Injective inverseX :=
  embedding_injective.comp weakInverse_injective

@[simp] theorem inX_zero : inX 0 = 0 := by
  rw [← InD.zero.inverse, InD.B_zero, map_zero]

theorem InD.pair (hy : InD y) (hv : InV v) :
    form y v = inner ℂ (inX v) (B y) :=
  (hy.weak rfl).2 v hv

theorem InD.energy (hy : InD y) : ‖second y‖ ^ 2 ≤ (inner ℂ (inX y) (B y)).re :=
  (form_coercive hy.1).trans_eq (congrArg Complex.re (hy.pair hy.1))

end ThinFilm
