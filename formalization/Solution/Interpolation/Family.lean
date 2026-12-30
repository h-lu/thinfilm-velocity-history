module

public import Solution.Interpolation.Smooth

/-! Finite-dimensional charts in smooth compactly supported controls.
Continuity is proved both in U and separately in each global Cᵏ seminorm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate BoundedContinuousFunction

namespace ThinFilm

variable {p : Setting} {w : Window} {D : Finset ℝ} {u : ℝ → ℝ}

structure Family (w : Window) (D : Finset ℝ) where
  basis : Data D →ₗ[ℝ] (ℝ → ℝ)
  smooth : ∀ x, SmoothInput w (basis x)
  F : Set ℝ
  compact : IsCompact F
  inside : F ⊆ Ioo w.a w.b
  support : ∀ x, tsupport (basis x) ⊆ F

theorem SmoothInput.diff_compact (h : SmoothInput w u) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j u) := by
  induction j with
  | zero => simpa using h.2.1
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

def SmoothInput.diff (h : SmoothInput w u) (j : ℕ) : ℝ →ᵇ ℝ :=
  let hc := h.1.continuous_iteratedDeriv j (by simp)
  let hm := (h.diff_compact j).exists_bound_of_continuous hc
  BoundedContinuousFunction.ofNormedAddCommGroup _ hc hm.choose hm.choose_spec

namespace Family
variable (A : Family w D)

def derivative (j : ℕ) : Data D →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (A.smooth x).diff j
      map_add' := by
        intro x y
        ext1 t
        change iteratedDeriv j (A.basis (x+y)) t = iteratedDeriv j (A.basis x) t +
          iteratedDeriv j (A.basis y) t
        rw [map_add,iteratedDeriv_add ((A.smooth _).1.contDiffAt.of_le (by simp))
          ((A.smooth _).1.contDiffAt.of_le (by simp))]
      map_smul' := by
        intro a x
        ext1 t
        change iteratedDeriv j (A.basis (a • x)) t = a • iteratedDeriv j (A.basis x) t
        rw [map_smul,iteratedDeriv_const_smul ((A.smooth _).1.contDiffAt.of_le (by simp))] }

theorem small {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : Data D), CkSmall (A.basis x) k δ := by
  apply (eventually_all_finite (finite_Iic k)).mpr
  intro j _
  have he := ((A.derivative j).continuous.tendsto 0).norm
  rw [map_zero,norm_zero] at he
  filter_upwards [he.eventually_lt_const hδ] with x hx
  intro t
  rw [← Real.norm_eq_abs]
  exact ((A.derivative j x).norm_coe_le_norm t).trans_lt hx

variable (hp : p.Valid) (B : Family p.w D)
include hp

theorem input (x : Data D) : Input p (complexify (B.basis x)) :=
  (B.smooth x).input hp

def coordinates : Data D →L[ℝ] U p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => control p (complexify (B.basis x))
      map_add' := by
        intro x y
        rw [map_add,show complexify (B.basis x + B.basis y) =
          complexify (B.basis x) + complexify (B.basis y) by ext1; simp [complexify]]
        exact (B.input hp x).control_add (B.input hp y) hp
      map_smul' := by
        intro a x
        rw [RingHom.id_apply,map_smul,show complexify (a • B.basis x) =
          (a:ℂ) • complexify (B.basis x) by ext1; simp [complexify]]
        rw [(B.input hp x).control_smul hp]
        exact Complex.coe_smul a (control p (complexify (B.basis x))) }

theorem coord_eq (x : Data D) : B.coordinates hp x = control p (complexify (B.basis x)) := rfl

theorem real (x : Data D) : B.coordinates hp x ∈ realPart p :=
  ⟨_,B.input hp x,rfl⟩

end Family
end ThinFilm
