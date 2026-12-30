module

public import Solution.Time.Limit

/-! Closedness in the full supremum norm. The same limit recovers every
quotient, with no reduction of the exponent. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n j : ℕ} {α a b s t : ℝ} {J : Set ℝ} {f : ℝ → F}

def slotL (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (j : ℕ) (s : ℝ) : Jet n F →L[ℂ] F :=
  (ContinuousLinearMap.fst ℂ F F).comp (lp.evalCLM ℂ (fun _ : Index n => F × F) ⊤
    (⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩,s,s))

omit [NormedSpace ℝ F] in
theorem slotL_apply [NormedSpace ℂ F] (u : Jet n F) (j : ℕ) (s : ℝ) :
    slotL n F j s u = slot u j s := rfl

theorem HolderPath.outside (hf : HolderPath n α J f) (hs : s ∉ J) :
    slot (jet n α J f) j s = 0 := by
  simp only [slot,hf.coe,jetData,ite_eq_right hs]

namespace JetLimit
variable {u : ℕ → ℝ → F} {x : Jet n F}
variable (hab : a < b) (hu : ∀ i, HolderPath n α (Icc a b) (u i))
  (hx : Tendsto (fun i => jet n α (Icc a b) (u i)) atTop (𝓝 x))
include hab hu hx

theorem level (hj : j ≤ n) (hs : s ∈ Icc a b) :
    Tendsto (fun i => iteratedDerivWithin j (u i) (Icc a b) s) atTop
      (𝓝 (iteratedDerivWithin j (slot x 0) (Icc a b) s)) := by
  rw [(recover hab hu hx hj).2 hs]
  exact (uniform hu hx hj).tendsto_at hs

theorem data : jetData n α (Icc a b) (slot x 0) = ⇑x := by
  funext z
  have ht : Tendsto (fun i => jetData n α (Icc a b) (u i) z) atTop (𝓝 (x z)) := by
    simp_rw [← (hu _).coe]
    exact ((lp.evalCLM ℝ (fun _ : Index n => F × F) ⊤ z).continuous.tendsto _).comp hx
  refine tendsto_nhds_unique ?_ ht
  rcases z with ⟨j,s,t⟩
  simp only [jetData]
  apply Tendsto.prodMk_nhds
  · by_cases hs : s ∈ Icc a b
    · simp only [ite_eq_left hs]
      exact level hab hu hx (Nat.le_of_lt_succ j.isLt) hs
    · simp only [ite_eq_right hs]
      exact tendsto_const_nhds
  · by_cases hs : s ∈ Icc a b ∧ t ∈ Icc a b ∧ s ≠ t
    · simp only [ite_eq_left hs]
      exact ((level hab hu hx le_rfl hs.1).sub (level hab hu hx le_rfl hs.2.1)).const_smul _
    · simp only [ite_eq_right hs]
      exact tendsto_const_nhds

theorem exact_limit :
    HolderPath n α (Icc a b) (slot x 0) ∧ jet n α (Icc a b) (slot x 0) = x := by
  have he := data hab hu hx
  have hp : HolderPath n α (Icc a b) (slot x 0) :=
    ⟨(recover hab hu hx le_rfl).1,by rw [he]; exact lp.memℓp x⟩
  exact ⟨hp,lp.ext (hp.coe.trans he)⟩

end JetLimit

theorem jet_closed (n : ℕ) (α : ℝ) (hab : a < b) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    IsClosed (jet n α (Icc a b) '' {f : ℝ → F | HolderPath n α (Icc a b) f}) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  choose u hu he using hx
  rw [← funext he] at hy
  exact ⟨slot y 0,JetLimit.exact_limit hab hu hy⟩

end ThinFilm
