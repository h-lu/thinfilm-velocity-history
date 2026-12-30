module

public import Solution.Time.Algebra

/-! A derivative chain passing to the limit in the actual jet coordinates.
Continuity of the successive entries closes the derivative identities at
both endpoints as well as in the interior. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n j : ℕ} {α a b s t : ℝ} {J : Set ℝ} {f g : ℝ → F}

theorem extend_deriv (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (g s) s)
    (hs : s ∈ Icc a b) : HasDerivWithinAt f (g s) (Icc a b) s := by
  have hcl := closure_Ioo hab.ne
  have ht : Tendsto (deriv f) (𝓝[Ioo a b] s) (𝓝 (g s)) := by
    apply ((hg s hs).mono Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).deriv.symm
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt,← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx => (hd _ hx).differentiableAt.differentiableWithinAt) (convex_Ioo _ _) isOpen_Ioo
  · rw [hcl]
    exact fun x hx => (hf x hx).mono Ioo_subset_Icc_self
  · simp only [← toSpanSingleton_deriv]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ F 1).continuous.tendsto _).comp ht

/-- A member at every level including the zeroth one. -/
def slot {F : Type} [NormedAddCommGroup F] {n : ℕ} (u : Jet n F) (j : ℕ) (s : ℝ) :=
  (u (⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩,s,s)).1

theorem HolderPath.slot_eq (hf : HolderPath n α J f) (hj : j ≤ n) (hs : s ∈ J) :
    slot (jet n α J f) j s = iteratedDerivWithin j f J s := by
  simp only [slot,hf.coe,jetData,ite_eq_left hs,min_eq_left hj]

theorem HolderPath.slot_zero (hf : HolderPath n α J f) (hs : s ∈ J) :
    slot (jet n α J f) 0 s = f s := by
  rw [hf.slot_eq (Nat.zero_le _) hs,iteratedDerivWithin_zero]

namespace JetLimit
variable {u : ℕ → ℝ → F} {x : Jet n F}
variable (hu : ∀ i, HolderPath n α J (u i))
  (hx : Tendsto (fun i => jet n α J (u i)) atTop (𝓝 x))
include hu hx

theorem uniform (hj : j ≤ n) :
    TendstoUniformlyOn (fun i => iteratedDerivWithin j (u i) J) (slot x j) atTop J := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with i hi
  intro s hs
  rw [dist_comm,← (hu i).slot_eq hj hs,dist_eq_norm]
  rw [dist_eq_norm] at hi
  apply lt_of_le_of_lt _ hi
  exact (norm_fst_le _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero
    (jet n α J (u i) - x) (⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩,s,s))

theorem continuous (hJ : UniqueDiffOn ℝ J) (hj : j ≤ n) :
    ContinuousOn (slot x j) J :=
  (uniform hu hx hj).continuousOn (Eventually.frequently (Eventually.of_forall fun i =>
    (hu i).1.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hJ))

variable (hab : a < b)
omit hu hx
variable (hu' : ∀ i, HolderPath n α (Icc a b) (u i))
  (hx' : Tendsto (fun i => jet n α (Icc a b) (u i)) atTop (𝓝 x))
include hab hu' hx'

theorem next (hj : j < n) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (slot x j) (slot x (j+1) s) (Icc a b) s := by
  have hJ := uniqueDiffOn_Icc hab
  refine extend_deriv hab (continuous hu' hx' hJ hj.le) (continuous hu' hx' hJ hj) ?_ hs
  intro y hy
  apply hasDerivAt_of_tendstoUniformlyOn (f := fun i => iteratedDerivWithin j (u i) (Icc a b)) isOpen_Ioo
    ((uniform hu' hx' (Nat.succ_le_of_lt hj)).mono Ioo_subset_Icc_self) _ _ hy
  · filter_upwards with i z hz
    rw [iteratedDerivWithin_succ]
    have hd := (hu' i).1.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast hj) hJ _ (Ioo_subset_Icc_self hz)
    exact hd.hasDerivWithinAt.hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hz) Ioo_subset_Icc_self)
  · exact fun _ hz => (uniform hu' hx' hj.le).tendsto_at (Ioo_subset_Icc_self hz)

theorem recover (hj : j ≤ n) :
    ContDiffOn ℝ j (slot x 0) (Icc a b) ∧
    EqOn (iteratedDerivWithin j (slot x 0) (Icc a b)) (slot x j) (Icc a b) := by
  have hJ := uniqueDiffOn_Icc hab
  induction j with
  | zero =>
    rw [iteratedDerivWithin_zero,Nat.cast_zero,contDiffOn_zero]
    exact ⟨continuous hu' hx' hJ hj,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨hc,he⟩ := ih (Nat.le_of_succ_le hj)
    have hd (s : ℝ) (hs : s ∈ Icc a b) := (next hab hu' hx' hj hs).congr he (he hs)
    have hnext : EqOn (iteratedDerivWithin (j+1) (slot x 0) (Icc a b))
        (slot x (j+1)) (Icc a b) := by
      rw [iteratedDerivWithin_succ]
      exact fun s hs => (hd s hs).derivWithin (hJ _ hs)
    refine ⟨?_,hnext⟩
    rw [contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ,contDiffOn_one_iff_derivWithin hJ]
    rw [iteratedDerivWithin_succ] at hnext
    exact ⟨hc,fun s hs => (hd s hs).differentiableWithinAt,(continuous hu' hx' hJ hj).congr hnext⟩

end JetLimit
end ThinFilm
