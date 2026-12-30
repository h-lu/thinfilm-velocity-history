module

public import Solution.Time.Derivatives
public import Solution.Space.Primitive

/-! Bounded time integration and linear estimates on jets. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.HolderPath
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {α T : ℝ} {J : Set ℝ} {f g : ℝ → F}

theorem integrate [CompleteSpace F] (hf : HolderPath n α (Icc 0 T) f) (hT : 0 < T) :
    HolderPath (n+1) α (Icc 0 T) (primitive 0 f) ∧
      ‖jet (n+1) α (Icc 0 T) (primitive 0 f)‖ ≤ (1+T)*‖jet n α (Icc 0 T) f‖ := by
  have hu := uniqueDiffOn_Icc hT
  apply next hu (fun _ ht => primitive_deriv hf.1.continuousOn ht) hf
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hT.le))
  intro t ht
  have hi := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_derivWithin_le
    (f := primitive 0 f)
    (fun x hx => (primitive_deriv hf.1.continuousOn hx).differentiableWithinAt)
    (fun x hx => by rw [(primitive_deriv hf.1.continuousOn hx).derivWithin (hu _ hx)]; exact hf.sup hx)
    (left_mem_Icc.mpr hT.le) ht
  rw [primitive_self,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_comm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (ht.2.trans (le_add_of_nonneg_left zero_le_one))
    (norm_nonneg _))

theorem add_bound (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    ‖jet n α J (f+g)‖ ≤ ‖jet n α J f‖ + ‖jet n α J g‖ := by
  rw [hf.jet_add hg hJ]
  exact norm_add_le _ _

variable [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

theorem sub (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    HolderPath n α J (f-g) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using hf.add (hg.smul hJ (-1)) hJ

theorem jet_sub (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    jet n α J (f-g) = jet n α J f - jet n α J g := by
  have he := hf.jet_add (hg.smul hJ (-1)) hJ
  rw [hg.jet_smul hJ,neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at he
  exact he

theorem sub_bound (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    ‖jet n α J (f-g)‖ ≤ ‖jet n α J f‖ + ‖jet n α J g‖ := by
  rw [hf.jet_sub hg hJ]
  exact norm_sub_le _ _

end ThinFilm.HolderPath
