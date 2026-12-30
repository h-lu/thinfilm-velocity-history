module

public import Solution.Time.Closed

/-! Shift estimates in the prescribed jet norm and exact compatibility
of the derivative with postcomposition by a continuous linear map. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.HolderPath
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n j : ℕ} {α C t : ℝ} {J : Set ℝ} {f g : ℝ → F}

theorem has (hf : HolderPath n α J f) (hn : 1 ≤ n) (ht : t ∈ J) :
    HasDerivWithinAt f (derivWithin f J t) J t :=
  (hf.1.differentiableOn (by exact_mod_cast (Nat.ne_of_gt hn)) t ht).hasDerivWithinAt

theorem step (hf : HolderPath (n+1) α J f) (hJ : UniqueDiffOn ℝ J) :
    HolderPath n α J (derivWithin f J) ∧
      ‖jet n α J (derivWithin f J)‖ ≤ ‖jet (n+1) α J f‖ := by
  apply of_bounds (hf.1.derivWithin hJ (by rw [Nat.cast_add,Nat.cast_one])) (norm_nonneg _)
  · intro j hj s hs
    rw [← iteratedDerivWithin_succ']
    exact hf.bound (Nat.succ_le_succ hj) hs
  intro s hs r hr
  rw [← iteratedDerivWithin_succ']
  exact hf.holder hs hr

theorem next (hJ : UniqueDiffOn ℝ J) (hd : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (hg : HolderPath n α J g) (hC : ‖jet n α J g‖ ≤ C)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ C) : HolderPath (n+1) α J f ∧ ‖jet (n+1) α J f‖ ≤ C := by
  have he : EqOn (derivWithin f J) g J := fun t ht => (hd t ht).derivWithin (hJ t ht)
  have ht (i : ℕ) : EqOn (iteratedDerivWithin (i+1) f J) (iteratedDerivWithin i g J) J := by
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr he
  refine of_bounds ?_ ((norm_nonneg _).trans hC) ?_ ?_
  · rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin hJ]
    refine ⟨fun t hs => (hd t hs).differentiableWithinAt,fun he' => ?_,hg.1.congr he⟩
    simp at he'
  · intro j hj s hs
    cases j with
    | zero => rw [iteratedDerivWithin_zero]; exact hf _ hs
    | succ j => rw [ht _ hs]; exact (hg.bound (Nat.le_of_succ_le_succ hj) hs).trans hC
  intro s hs r hr
  rw [ht _ hs,ht _ hr]
  exact (hg.holder hs hr).trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem post_eq (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (L : F →L[ℝ] G)
    (hj : j ≤ n) : EqOn (iteratedDerivWithin j (fun t => L (f t)) J)
      (fun t => L (iteratedDerivWithin j f J t)) J := by
  induction j with
  | zero => simp only [iteratedDerivWithin_zero]; exact fun _ _ => rfl
  | succ j ih =>
    intro t ht
    have hd := (hf.1.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast Nat.lt_of_succ_le hj) hJ t ht).hasDerivWithinAt
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ]
    have he := ih (Nat.le_of_succ_le hj)
    exact ((L.hasFDerivAt.comp_hasDerivWithinAt t hd).congr he (he ht)).derivWithin (hJ _ ht)

theorem post (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (L : F →L[ℝ] G) :
    HolderPath n α J (fun t => L (f t)) ∧
      ‖jet n α J (fun t => L (f t))‖ ≤ ‖L‖ * ‖jet n α J f‖ := by
  apply of_bounds (f := fun t => L (f t)) (L.contDiff.comp_contDiffOn hf.1) (by positivity)
  · intro j hj t ht
    rw [hf.post_eq hJ L hj ht]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.bound hj ht) (norm_nonneg _))
  intro s hs r hr
  rw [hf.post_eq hJ L le_rfl hs,hf.post_eq hJ L le_rfl hr,← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.holder hs hr) (norm_nonneg _))

theorem postC [NormedSpace ℂ F] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
    (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (L : F →L[ℂ] G) :
    HolderPath n α J (fun t => L (f t)) ∧
      ‖jet n α J (fun t => L (f t))‖ ≤ ‖L‖ * ‖jet n α J f‖ := by
  have h := hf.post hJ (L.restrictScalars ℝ)
  rw [ContinuousLinearMap.norm_restrictScalars] at h
  exact h

end ThinFilm.HolderPath
