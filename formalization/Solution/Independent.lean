module

public import Solution.Logarithmic

/-! Analytic continuation to the first active translated singularity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {k g : ℝ → ℝ}

/-- A nonzero multiple of the response at a vanishing lag cannot agree
on the left with the negative of a continuous remainder. -/
theorem Kernel.no_removal (hk : Kernel k g) {e v : ℝ} (hv : v ≠ 0)
    {F : ℝ → ℝ} (hf : ContinuousAt F e) (h : ∀ s < e, v*g (e-s) + F s = 0) : False := by
  obtain ⟨b,hb,hu⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  obtain ⟨t,ht,hg⟩ := (logarithmic_singularity k g hk).2 b hb ((|F e|+1)/|v|)
  have hc := hu (x := e-t) (by
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht.1]
    exact ht.2)
  have he := eq_neg_of_add_eq_zero_left (h (e-t) (sub_lt_self _ ht.1))
  rw [sub_sub_cancel] at he
  rw [div_lt_iff₀ (abs_pos.mpr hv),mul_comm _ |v|,← abs_mul,he,abs_neg] at hg
  rw [Real.dist_eq] at hc
  linarith [(abs_sub_abs_le_abs_sub (F (e-t)) (F e))]

theorem Kernel.analytic (hk : Kernel k g) : AnalyticOnNhd ℝ g (Ioi 0) := by
  obtain ⟨_,_,_,_,_,_,_,hg,_⟩ := hk
  exact hg

theorem Kernel.translate_sum (hk : Kernel k g) {ι : Type} (N : Finset ι)
    (v d : ι → ℝ) (T s : ℝ) (hs : ∀ i ∈ N, s < T + d i) :
    AnalyticAt ℝ (fun x => ∑ i ∈ N, v i * g (T + d i - x)) s := by
  apply Finset.analyticAt_fun_sum
  intro i hi
  refine analyticAt_const.mul (AnalyticAt.fun_comp (f := fun x : ℝ => T + d i - x)
    (hk.analytic _ ?_) (analyticAt_const.sub analyticAt_id))
  exact sub_pos.mpr (hs i hi)

/-- The linear independence in §1 and the proof of Proposition 6.1, on each subinterval. -/
theorem independent_translates (k g : ℝ → ℝ) (hk : Kernel k g)
    (w : Window) (hw : w.Valid) (D : Finset ℝ) (hD : Delays w D)
    (a b : ℝ) (hab : a < b) (hsub : Ioo a b ⊆ Ioo w.a w.b)
    (c : ℝ) (v : ↥D → ℝ)
    (h : ∀ s ∈ Ioo a b, c + ∑ d : ↥D, v d * g (w.T + d.val - s) = 0) :
    c = 0 ∧ v = 0 := by
  classical
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  suffices hv : v = 0 by
    refine ⟨?_,hv⟩
    simpa [hv] using h x hx
  by_contra hn
  let N := Finset.univ.filter (fun i => v i ≠ 0)
  have hN (i : ↥D) : i ∈ N ↔ v i ≠ 0 := by simp [N]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image N Subtype.val ⟨j,(hN _).mpr hj⟩
  let e := w.T + i.val
  let f := fun s : ℝ => c + ∑ d ∈ N, v d * g (w.T + d.val - s)
  have ha : AnalyticOnNhd ℝ f (Iio e) := by
    intro s hs
    apply analyticAt_const.add
    exact hk.translate_sum N v Subtype.val w.T s fun d hd =>
      lt_of_lt_of_le hs (add_le_add_right (hmin d hd) w.T)
  have hzero : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    unfold f
    rw [Finset.sum_subset (Finset.subset_univ N) (fun d _ hd => by
      rw [not_not.mp (mt (hN d).mpr hd),zero_mul])]
    exact h s hs
  have hxe : x ∈ Iio e :=
    ((hsub hx).2.trans hw.2.2.2.1).trans_le (le_add_of_nonneg_right (hD i i.property).1)
  have hfull := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Iio hxe hzero
  have hrest := hk.translate_sum (N.erase i) v Subtype.val w.T e (fun d hd => by
    obtain ⟨hdi,hnd⟩ := Finset.mem_erase.mp hd
    exact add_lt_add_right (lt_of_le_of_ne (hmin d hnd) (fun he => hdi (Subtype.ext he.symm))) w.T)
  apply hk.no_removal (e := e) ((hN _).mp hi) (continuousAt_const (y := c) |>.add hrest.continuousAt)
  intro s hs
  have he : f s = 0 := hfull (show s ∈ Iio e from hs)
  unfold f at he
  rw [← Finset.add_sum_erase _ _ hi] at he
  dsimp [e]
  linarith

end ThinFilm
