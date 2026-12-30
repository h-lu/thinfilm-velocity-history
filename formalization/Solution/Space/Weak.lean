module

public import Solution.Space.Pairing

/-! The closed range argument for the complex form. Mathlib's Lax–Milgram
interface takes a real bilinear form. Here we use its Hilbert representation
for complex sesquilinear forms and a real-part estimate on the representing
operator. The same argument will apply to rotations of the operator. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {δ : ℝ} {A : E →L[ℂ] E}

def LowerReal (δ : ℝ) (A : E →L[ℂ] E) : Prop :=
  ∀ u, δ * ‖u‖ ^ 2 ≤ (inner ℂ u (A u)).re

theorem LowerReal.adjoint (h : LowerReal δ A) : LowerReal δ A.adjoint := by
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]
  exact h u

omit [CompleteSpace E] in
theorem LowerReal.lower (h : LowerReal δ A) (u : E) : δ * ‖u‖ ≤ ‖A u‖ := by
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · rw [← hu, mul_zero]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_left_comm, ← sq]
    exact (h u).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

omit [CompleteSpace E] in
theorem LowerReal.anti (h : LowerReal δ A) (hd : 0 < δ) :
    AntilipschitzWith (δ⁻¹).toNNReal A := by
  apply A.antilipschitz_of_bound
  intro u
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hd.le), le_inv_mul_iff₀ hd]
  exact h.lower u

theorem LowerReal.range (h : LowerReal δ A) (hd : 0 < δ) :
    LinearMap.range A.toLinearMap = ⊤ := by
  have hClosed : IsClosed (LinearMap.range A.toLinearMap : Set E) :=
    (h.anti hd).isClosed_range A.uniformContinuous
  let _ : CompleteSpace (LinearMap.range A.toLinearMap) := hClosed.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  have he : A.adjoint x = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    exact hx _ ⟨v,rfl⟩
  exact (h.adjoint.anti hd).injective (he.trans (map_zero A.adjoint).symm)

def LowerReal.equiv (h : LowerReal δ A) (hd : 0 < δ) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr (h.anti hd).injective)
    (h.range hd)

theorem LowerReal.equiv_apply (h : LowerReal δ A) (hd : 0 < δ) (x : E) :
    h.equiv hd x = A x := rfl

theorem LowerReal.solve (h : LowerReal δ A) (hd : 0 < δ) (x : E) :
    A ((h.equiv hd).symm x) = x :=
  (h.equiv hd).apply_symm_apply x

end

theorem formOp_lower : LowerReal 1 formOp := by
  intro u
  rw [one_mul]
  exact formOp_coercive u

def formIso : V ≃L[ℂ] V := formOp_lower.equiv zero_lt_one
def weakInverse : X →L[ℂ] V := formIso.symm.toContinuousLinearMap.comp embedding.adjoint

theorem formOp_weakInverse (f : X) : formOp (weakInverse f) = embedding.adjoint f :=
  formIso.apply_symm_apply _

/-- The weak identity in the paper's conjugation convention. -/
def Weak (y : Profile) (f : X) : Prop :=
  InV y ∧ ∀ v, InV v → form y v = inner ℂ (inX v) f

variable {y v : Profile} {f : X}

theorem weak_iff (hy : InV y) :
    Weak y f ↔ formOp (inV y) = embedding.adjoint f := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro u
    have he := formOp_apply hy (profileV_in u)
    rw [inV_profileV] at he
    rw [he, h.2 _ (profileV_in u), ContinuousLinearMap.adjoint_inner_right]
    rfl
  · intro h
    refine ⟨hy, fun v hv => ?_⟩
    rw [← formOp_apply hy hv, h, ContinuousLinearMap.adjoint_inner_right, hv.embedding]

theorem weak_solve (f : X) : Weak (profileV (weakInverse f)) f := by
  rw [weak_iff (profileV_in _), inV_profileV, formOp_weakInverse]

theorem Weak.coord (h : Weak y f) : inV y = weakInverse f :=
  formIso.injective (((weak_iff h.1).mp h).trans (formOp_weakInverse f).symm)

theorem Weak.unique (h : Weak y f) (k : Weak v f) : EqOn y v (Icc 0 R) :=
  h.1.profile.symm.trans (by rw [h.coord, ← k.coord]; exact k.1.profile)

theorem Weak.bound (h : Weak y f) : ‖second y‖ ≤ ‖weakInverse‖ * ‖f‖ := by
  rw [← h.1.norm, h.coord]
  exact weakInverse.le_opNorm f

theorem weakInverse_injective : Function.Injective weakInverse := by
  intro x y he
  have h : embedding.adjoint x = embedding.adjoint y := by
    rw [← formOp_weakInverse, ← formOp_weakInverse, he]
  apply sub_eq_zero.mp
  apply zero_of_pairings
  intro v hv
  rw [← hv.embedding, ← ContinuousLinearMap.adjoint_inner_right, map_sub, h, sub_self,
    inner_zero_right]

end ThinFilm
