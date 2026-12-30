module

public import Solution.Regular.Projection

/-! Recovering the lower derivative classes as bounded linear functions
of the second derivative. Both integration constants vanish by (2.4). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

def flatInt : Flat →L[ℂ] Flat :=
  LinearMap.mkContinuous
    { toFun := fun f => squareClass (dx 0 R) (primitive 0 (f : Profile))
      map_add' := by
        intro f g
        rw [← square_add (prim_lp length_pos.le (Lp.memLp f))
          (prim_lp length_pos.le (Lp.memLp g))]
        apply square_congr (prim_lp length_pos.le (Lp.memLp _))
        filter_upwards [dx_ae 0 R] with z hz
        have hx := Ioo_subset_Icc_self hz
        exact (primitive_congr (Lp.coeFn_add f g) hx).trans
          (primitive_add (Lp.memLp f) (Lp.memLp g) hx)
      map_smul' := by
        intro s f
        rw [RingHom.id_apply,← square_smul s (prim_lp length_pos.le (Lp.memLp f))]
        apply square_congr (prim_lp length_pos.le (Lp.memLp _))
        filter_upwards [dx_ae 0 R] with z hz
        rw [primitive_congr (Lp.coeFn_smul s f) (Ioo_subset_Icc_self hz),primitive_smul] }
    (Real.sqrt (R-0) * Real.sqrt (R-0)) (by
      intro f
      rw [mul_assoc]
      apply square_sup (prim_lp length_pos.le (Lp.memLp _)) length_pos.le (by positivity)
      intro z hz
      have h := primitive_bound hz (Lp.memLp f)
      rw [square_repr] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (sub_le_sub hz.2 le_rfl)) (norm_nonneg _)))

theorem flatInt_eq {f g : Profile} (hf : MemLp f 2 (dx 0 R))
    (he : EqOn g (primitive 0 f) (Icc 0 R)) :
    flatInt (squareClass (dx 0 R) f) = squareClass (dx 0 R) g := by
  apply square_congr (prim_lp length_pos.le (Lp.memLp (squareClass (dx 0 R) f)))
  filter_upwards [dx_ae 0 R] with x hx
  rw [primitive_congr (square_ae hf) (Ioo_subset_Icc_self hx),he (Ioo_subset_Icc_self hx)]

def level : ℕ → V →L[ℂ] Flat
  | 0 => flatInt.comp (flatInt.comp V.subtypeL)
  | 1 => flatInt.comp V.subtypeL
  | _ => V.subtypeL

theorem InV.level_eq {v : Profile} (hv : InV v) (j : ℕ) (hj : j ≤ 2) :
    level j (inV v) = squareClass (dx 0 R) (dz j v) := by
  have he : flatInt (inV v).val = squareClass (dx 0 R) (dz 1 v) := by
    rw [hv.val]; exact flatInt_eq hv.curve_mem hv.slope
  interval_cases j
  · change flatInt (flatInt (inV v).val) = _
    rw [he,show dz 0 v = v from iteratedDerivWithin_zero]
    exact flatInt_eq hv.slope_mem hv.value
  · exact he
  · exact hv.val

end ThinFilm
