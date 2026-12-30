module

public import Solution.Time.Jet

/-! Linear operations in the bounded array coordinates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n j : ℕ} {α C s t : ℝ} {J : Set ℝ} {f g : ℝ → F}

namespace HolderPath

theorem const (n : ℕ) (α : ℝ) (J : Set ℝ) (x : F) :
    HolderPath n α J (fun _ => x) ∧ ‖jet n α J (fun _ => x)‖ ≤ ‖x‖ := by
  apply of_bounds contDiffOn_const (norm_nonneg _)
  · intro j _ s _
    rw [iteratedDerivWithin_const]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · intro s _ t _
    rw [iteratedDerivWithin_const,iteratedDerivWithin_const,sub_self,norm_zero]
    positivity

theorem zero (n : ℕ) (α : ℝ) (J : Set ℝ) : HolderPath n α J (0 : ℝ → F) :=
  (const n α J (0 : F)).1

@[simp] theorem jet_zero : jet n α J (0 : ℝ → F) = 0 :=
  norm_le_zero_iff.mp ((const n α J (0 : F)).2.trans_eq (norm_zero))

theorem data_add (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    jetData n α J (f+g) = jetData n α J f + jetData n α J g := by
  have he (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ J) :=
    iteratedDerivWithin_add (n := j) hx hJ ((hf.1 x hx).of_le (by exact_mod_cast hj))
      ((hg.1 x hx).of_le (by exact_mod_cast hj))
  funext i
  rcases i with ⟨i,s,t⟩
  simp only [jetData,Pi.add_apply,Prod.mk_add_mk]
  apply Prod.ext
  · dsimp only
    split_ifs with hs
    · exact he _ (Nat.le_of_lt_succ i.isLt) _ hs
    · simp
  · dsimp only
    split_ifs with hs
    · rw [he _ le_rfl _ hs.1,he _ le_rfl _ hs.2.1,add_sub_add_comm,smul_add]
    · simp

theorem add (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    HolderPath n α J (f+g) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [hf.data_add hg hJ]
  exact hf.2.add hg.2

theorem jet_add (hf : HolderPath n α J f) (hg : HolderPath n α J g) (hJ : UniqueDiffOn ℝ J) :
    jet n α J (f+g) = jet n α J f + jet n α J g := by
  apply lp.ext
  rw [(hf.add hg hJ).coe,lp.coeFn_add,hf.coe,hg.coe,hf.data_add hg hJ]

variable [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

theorem data_smul (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (c : ℂ) :
    jetData n α J (c • f) = c • jetData n α J f := by
  have he (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ J) :=
    iteratedDerivWithin_const_smul (n := j) hx hJ c ((hf.1 x hx).of_le (by exact_mod_cast hj))
  funext i
  rcases i with ⟨i,s,t⟩
  simp only [jetData,Pi.smul_apply,Prod.smul_mk]
  apply Prod.ext
  · dsimp only
    split_ifs with hs
    · exact he _ (Nat.le_of_lt_succ i.isLt) _ hs
    · simp
  · dsimp only
    split_ifs with hs
    · rw [he _ le_rfl _ hs.1,he _ le_rfl _ hs.2.1,← smul_sub,smul_comm]
    · simp

theorem smul (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (c : ℂ) :
    HolderPath n α J (c • f) := by
  refine ⟨hf.1.const_smul c,?_⟩
  rw [hf.data_smul hJ]
  exact hf.2.const_smul c

theorem jet_smul (hf : HolderPath n α J f) (hJ : UniqueDiffOn ℝ J) (c : ℂ) :
    jet n α J (c • f) = c • jet n α J f := by
  apply lp.ext
  rw [(hf.smul hJ c).coe,lp.coeFn_smul,hf.coe,hf.data_smul hJ]

end HolderPath

end ThinFilm
