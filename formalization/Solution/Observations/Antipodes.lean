module

public import Solution.External.BorsukUlam
public import Solution.Sampling.Distinguish

/-! Application of the sup-norm Borsuk–Ulam theorem on a sphere contained
in a given neighborhood. Only continuity on the specified set is needed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Metric

variable {m : ℕ} {D : Finset ℝ}

theorem small_antipodes {s : Set (Fin (m+1) → ℝ)} (hs : s ∈ 𝓝 0)
    {f : (Fin (m+1) → ℝ) → (Fin m → ℝ)} (hf : ContinuousOn f s) :
    ∃ x ∈ s, -x ∈ s ∧ x ≠ -x ∧ f x = f (-x) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let g := fun x => f (r • x) - f (-(r • x))
  have ho : Function.Odd g := by
    intro x
    simp only [g,smul_neg,neg_neg,neg_sub]
  have hnorm (x : Fin (m+1) → ℝ) (hx : x ∈ sphere 0 1) : ‖r • x‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp hx,mul_one,Real.norm_of_nonneg hr.le]
  have hp : MapsTo (fun x => r • x) (sphere 0 1) s :=
    fun x hx => h (mem_closedBall_zero_iff.mpr (hnorm x hx).le)
  have hn : MapsTo (fun x => -(r • x)) (sphere 0 1) s := by
    intro x hx
    exact h (mem_closedBall_zero_iff.mpr (by rw [norm_neg,hnorm x hx]))
  have hc : Continuous (fun x : Fin (m+1) → ℝ => r • x) := by fun_prop
  have hg : ContinuousOn g (sphere 0 1) :=
    (hf.comp hc.continuousOn hp).sub (hf.comp hc.neg.continuousOn hn)
  obtain ⟨x,hx,he⟩ := borsukUlam_pi (Nat.lt_succ_self m) g hg ho
  refine ⟨r • x,hp hx,hn hx,Ne.symm (neg_ne_self.mpr ?_),sub_eq_zero.mp he⟩
  exact norm_pos_iff.mp (by rw [hnorm x hx]; exact hr)

/-- The slice of data with zero displacement, indexed by the chosen delays. -/
def slice (e : ↥D ≃ Fin (m+1)) : (Fin (m+1) → ℝ) →L[ℝ] Data D :=
  (0 : (Fin (m+1) → ℝ) →L[ℝ] ℝ).prod
    (ContinuousLinearMap.pi fun d : ↥D => ContinuousLinearMap.proj (e d))

theorem sample_pair (hcard : D.card = m+1) {s : Set (Data D)} (hs : s ∈ 𝓝 0)
    {f : Data D → (Fin m → ℝ)} (hf : ContinuousOn f s) :
    ∃ y ∈ s, ∃ z ∈ s, y.1 = 0 ∧ z.1 = 0 ∧ f y = f z ∧ ∃ d, y.2 d ≠ z.2 d := by
  let e := Finset.equivFinOfCardEq hcard
  have h : slice e ⁻¹' s ∈ 𝓝 0 :=
    (slice e).continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hs)
  obtain ⟨x,hx,hn,hne,he⟩ := small_antipodes h
    (hf.comp (slice e).continuous.continuousOn (mapsTo_preimage _ _))
  refine ⟨_,hx,_,hn,rfl,rfl,he,?_⟩
  by_contra! hall
  apply hne
  ext1 i
  obtain ⟨d,rfl⟩ := e.surjective i
  exact hall d

end ThinFilm
