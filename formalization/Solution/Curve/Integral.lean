module

public import Solution.Curve.Lower

/-! The Volterra primitive in the full-interval coordinates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {p : Setting}

abbrev PathSpace (hp : p.Valid) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] := Curve (fullTime hp) F

namespace Curve

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] {t : ℝ}
variable (hp : p.Valid)

theorem integrated (x : PathSpace hp F) :
    HolderPath 1 p.α p.w.times (primitive 0 (path x)) ∧
      ‖jet 1 p.α p.w.times (primitive 0 (path x))‖ ≤ (1+p.w.τ)*‖x‖ := by
  have h := (data x).1.integrate hp.1.tau
  exact ⟨h.1,h.2.trans_eq (congrArg ((1+p.w.τ) * ·)
    (congrArg (‖·‖) (data x).2))⟩

theorem prim_d (x : PathSpace hp F) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (primitive 0 (path x)) (ev t x) p.w.times t :=
  primitive_deriv (data x).1.1.continuousOn ht

def accum : PathSpace hp F →L[ℂ] PathSpace hp F :=
  linear (fullTime hp) (fun x => primitive 0 (path x)) ((fullTime hp).cost * (1+p.w.τ))
    (fun x => by
      have h := integrated hp x
      have k := h.1.lower (fullTime hp)
      rw [mul_assoc]
      exact ⟨k.1,k.2.trans (mul_le_mul_of_nonneg_left h.2 (fullTime hp).cost_pos.le)⟩)
    (by
      intro x y
      apply (fullTime hp).match_values (f := primitive 0 (path (x+y)))
        (g := primitive 0 (path x) + primitive 0 (path y)) (d := path (x+y))
      · simp [fullTime]
      · exact fun _ ht => prim_d hp _ ht
      · intro t ht
        rw [path,map_add]
        exact (prim_d hp x ht).add (prim_d hp y ht))
    (by
      intro a x
      apply (fullTime hp).match_values (f := primitive 0 (path (a • x)))
        (g := a • primitive 0 (path x)) (d := path (a • x))
      · simp [fullTime]
      · exact fun _ ht => prim_d hp _ ht
      · intro t ht
        rw [path,map_smul]
        exact clm_dw (ContinuousLinearMap.lsmul ℂ ℂ a) (prim_d hp x ht))

theorem eval_accum (x : PathSpace hp F) (ht : t ∈ p.w.times) :
    ev t (accum hp x) = primitive 0 (path x) t := by
  rw [accum,eval_linear _ _ _ _ _ _ _ ht]

@[simp] theorem accum_zero (x : PathSpace hp F) : ev 0 (accum hp x) = 0 := by
  rw [eval_accum hp x hp.initial,primitive_self]

theorem accum_d (x : PathSpace hp F) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (path (accum hp x)) (ev t x) p.w.times t :=
  (prim_d hp x ht).congr (fun _ hs => eval_accum hp x hs) (eval_accum hp x ht)

theorem accum₂ (x : PathSpace hp F) :
    HolderPath 2 p.α p.w.times (path (accum hp (accum hp x))) := by
  have h := (integrated hp x).1.congr
    (g := path (accum hp x)) (fun _ ht => (eval_accum hp x ht).symm)
  exact (h.integrate hp.1.tau).1.congr fun _ ht => (eval_accum hp _ ht).symm

end Curve
end ThinFilm
