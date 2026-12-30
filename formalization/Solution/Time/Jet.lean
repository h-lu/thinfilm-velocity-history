module

public import Solution.Definitions

/-! Recover the derivatives and the Hölder inequalities from the approved
bounded arrays, including the zero conventions off the time interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n j : ℕ} {α C s t : ℝ} {J : Set ℝ} {f g : ℝ → F}

namespace HolderPath

theorem coe (hf : HolderPath n α J f) :
    ⇑(jet n α J f) = jetData n α J f := by
  rw [jet,dite_eq_left hf.2]

theorem first (hf : HolderPath n α J f) (hj : j ≤ n) (hs : s ∈ J) (t : ℝ) :
    (jet n α J f (⟨j,Nat.lt_succ_of_le hj⟩,s,t)).1 = iteratedDerivWithin j f J s := by
  simp only [hf.coe,jetData,ite_eq_left hs]

theorem value (hf : HolderPath n α J f) (hs : s ∈ J) :
    (jet n α J f (0,s,s)).1 = f s := by
  simp only [hf.coe,jetData,ite_eq_left hs,Fin.val_zero,iteratedDerivWithin_zero]

theorem bound (hf : HolderPath n α J f) (hj : j ≤ n) (hs : s ∈ J) :
    ‖iteratedDerivWithin j f J s‖ ≤ ‖jet n α J f‖ := by
  rw [← hf.first hj hs s]
  exact (norm_fst_le _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)

theorem sup (hf : HolderPath n α J f) (hs : s ∈ J) : ‖f s‖ ≤ ‖jet n α J f‖ := by
  simpa only [iteratedDerivWithin_zero] using hf.bound (Nat.zero_le n) hs

theorem holder (hf : HolderPath n α J f) (hs : s ∈ J) (ht : t ∈ J) :
    ‖iteratedDerivWithin n f J s - iteratedDerivWithin n f J t‖ ≤
      ‖jet n α J f‖ * |s-t| ^ α := by
  by_cases hst : s = t
  · rw [hst,sub_self,norm_zero]
    positivity
  have h := (norm_snd_le _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (jet n α J f) (0,s,t))
  have hp := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hst)) α
  simp only [hf.coe,jetData,ite_eq_left (show s ∈ J ∧ t ∈ J ∧ s ≠ t from ⟨hs,ht,hst⟩),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at h
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hp).mp h

theorem data_eq (h : EqOn f g J) :
    jetData n α J f = jetData n α J g := by
  funext i
  rcases i with ⟨i,s,t⟩
  simp only [jetData]
  apply Prod.ext
  · dsimp only
    split_ifs with hs
    · exact iteratedDerivWithin_congr h hs
    · rfl
  · dsimp only
    split_ifs with hs
    · rw [iteratedDerivWithin_congr h hs.1,iteratedDerivWithin_congr h hs.2.1]
    · rfl

theorem jet_eq (h : EqOn f g J) :
    jet n α J f = jet n α J g := by
  unfold jet
  rw [data_eq h]

theorem eq_iff (hf : HolderPath n α J f) (hg : HolderPath n α J g) :
    jet n α J f = jet n α J g ↔ EqOn f g J := by
  refine ⟨fun h s hs => ?_,jet_eq⟩
  rw [← hf.value hs, ← hg.value hs, h]

theorem congr (hf : HolderPath n α J f) (h : EqOn f g J) : HolderPath n α J g := by
  refine ⟨hf.1.congr h.symm,?_⟩
  rw [← data_eq h]
  exact hf.2

theorem of_bounds (hc : ContDiffOn ℝ n f J) (hC : 0 ≤ C)
    (hs : ∀ j ≤ n, ∀ s ∈ J, ‖iteratedDerivWithin j f J s‖ ≤ C)
    (hd : ∀ s ∈ J, ∀ t ∈ J, ‖iteratedDerivWithin n f J s - iteratedDerivWithin n f J t‖ ≤
      C * |s-t|^α) : HolderPath n α J f ∧ ‖jet n α J f‖ ≤ C := by
  have hb : ∀ i, ‖jetData n α J f i‖ ≤ C := by
    rintro ⟨i,s,t⟩
    simp only [jetData,Prod.norm_def,max_le_iff]
    constructor
    · split_ifs with h
      · exact hs _ (Nat.le_of_lt_succ i.isLt) s h
      · rwa [norm_zero]
    · split_ifs with h
      · have hp := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h.2.2)) α
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
        exact hd _ h.1 _ h.2.1
      · rwa [norm_zero]
  have hf : HolderPath n α J f :=
    ⟨hc,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hb i⟩⟩
  exact ⟨hf,lp.norm_le_of_forall_le hC fun i => by rw [hf.coe]; exact hb i⟩

end HolderPath
end ThinFilm
