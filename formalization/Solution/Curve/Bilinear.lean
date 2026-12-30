module

public import Solution.Curve.Linear

/-! Pointwise lifting of any bounded bilinear map. The two terms in the
increment estimate preserve the exponent on the original closed interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Curve
open ContinuousLinearMap

variable {c : Clock} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  {s t : ℝ}

omit [IsScalarTower ℝ ℂ G] in
theorem bilin_holder (L : E →L[ℂ] F →L[ℂ] G) (x : Curve c E) (y : Curve c F) :
    HolderPath 0 c.α c.J (fun t => L (ev t x) (ev t y)) ∧
    ‖jet 0 c.α c.J (fun t => L (ev t x) (ev t y))‖ ≤ 2*‖L‖*‖x‖*‖y‖ := by
  apply bounds c (by positivity)
  · intro t ht
    apply (L.le_opNorm₂ ..).trans
    simp only [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (sup x ht) (sup y ht)
      (norm_nonneg _) (norm_nonneg _)) (norm_nonneg L)).trans
      (le_mul_of_one_le_left (by positivity : 0 ≤ ‖L‖ * (‖x‖ * ‖y‖)) (by norm_num : (1:ℝ) ≤ 2))
  intro t ht s hs
  rw [show L (ev t x) (ev t y) - L (ev s x) (ev s y) =
    L (ev t x - ev s x) (ev t y) + L (ev s x) (ev t y - ev s y) by
      rw [map_sub,sub_apply,map_sub]
      abel]
  apply (norm_add_le ..).trans
  apply (add_le_add (L.le_opNorm₂ ..) (L.le_opNorm₂ ..)).trans
  apply (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (holder x ht hs) (norm_nonneg L))
    (sup y ht) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (sup x hs) (norm_nonneg L))
      (holder y ht hs) (norm_nonneg _) (by positivity))).trans_eq
  ring

def mul (L : E →L[ℂ] F →L[ℂ] G) (x : Curve c E) (y : Curve c F) : Curve c G :=
  mk c _ (bilin_holder L x y).1

theorem eval_mul (L : E →L[ℂ] F →L[ℂ] G) (x : Curve c E) (y : Curve c F) (ht : t ∈ c.J) :
    ev t (mul L x y) = L (ev t x) (ev t y) := eval_mk (bilin_holder L x y).1 ht

def bilin (c : Clock) (L : E →L[ℂ] F →L[ℂ] G) :
    Curve c E →L[ℂ] Curve c F →L[ℂ] Curve c G :=
  (LinearMap.mk₂ ℂ (fun (x : Curve c E) (y : Curve c F) => mul L x y)
    (fun _ _ _ => ext (fun t ht => by simp [eval_mul _ _ _ ht]))
    (fun _ _ _ => ext (fun t ht => by simp [eval_mul _ _ _ ht]))
    (fun _ _ _ => ext (fun t ht => by simp [eval_mul _ _ _ ht]))
    (fun _ _ _ => ext (fun t ht => by simp [eval_mul _ _ _ ht]))).mkContinuous₂
    (2*‖L‖) (fun x y => (bilin_holder L x y).2)

theorem eval_bilin (L : E →L[ℂ] F →L[ℂ] G) (x : Curve c E) (y : Curve c F) (ht : t ∈ c.J) :
    ev t (bilin c L x y) = L (ev t x) (ev t y) := eval_mul L x y ht

end ThinFilm.Curve
