module

public import Solution.Regular.Global

/-! Joint continuity on compact rectangles, including a quantitative
passage from uniform spatial convergence to the L² norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

def Joint (T a : ℝ) (u : Field) :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 T ×ˢ Icc a R)

namespace Joint
variable {T a t : ℝ} {u v : Field}

theorem congr (h : Joint T a u) (he : ∀ t ∈ Icc 0 T, EqOn (u t) (v t) (Icc a R)) :
    Joint T a v :=
  ContinuousOn.congr h (fun _ hp => (he _ hp.1 hp.2).symm)

theorem add (h : Joint T a u) (k : Joint T a v) : Joint T a (fun t z => u t z + v t z) :=
  ContinuousOn.add h k

theorem sub (h : Joint T a u) (k : Joint T a v) : Joint T a (fun t z => u t z - v t z) :=
  ContinuousOn.sub h k

theorem neg (h : Joint T a u) : Joint T a (fun t z => -u t z) := ContinuousOn.neg h

theorem mul (h : Joint T a u) (k : Joint T a v) : Joint T a (fun t z => u t z * v t z) :=
  ContinuousOn.mul h k

theorem div (h : Joint T a u) (k : Joint T a v)
    (hn : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc a R, v t z ≠ 0) :
    Joint T a (fun t z => u t z / v t z) :=
  ContinuousOn.div h k (fun _ hp => hn _ hp.1 _ hp.2)

theorem pow (h : Joint T a u) (n : ℕ) : Joint T a (fun t z => u t z ^ n) := ContinuousOn.pow h n

theorem const (c : ℂ) : Joint T a (fun _ _ => c) := continuousOn_const

theorem time {f : Profile} (h : ContinuousOn f (Icc 0 T)) : Joint T a (fun t _ => f t) :=
  h.comp continuous_fst.continuousOn (fun _ hx => hx.1)

theorem space {f : Profile} (h : ContinuousOn f (Icc a R)) : Joint T a (fun _ => f) :=
  h.comp continuous_snd.continuousOn (fun _ hx => hx.2)

theorem slice (h : Joint T a u) (ht : t ∈ Icc 0 T) : ContinuousOn (u t) (Icc a R) := by
  have he : MapsTo (fun z => (t,z)) (Icc a R) (Icc 0 T ×ˢ Icc a R) := fun _ hz => ⟨ht,hz⟩
  have hh : ContinuousOn (fun z : ℝ => (t,z)) (Icc a R) := (continuous_const.prodMk continuous_id).continuousOn
  unfold Joint at h
  have hh' := h.comp hh he
  exact hh'

theorem square (h : Joint T a u) (ha : a < R) :
    ContinuousOn (fun t => squareClass (dx a R) (u t)) (Icc 0 T) := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hp : 0 < √(R-a) := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu _ (div_pos (half_pos hε) hp)
  refine ⟨δ,hδ,fun s hs hst => ?_⟩
  have hm := memLp_cts (h.slice hs)
  have hn := memLp_cts (h.slice ht)
  rw [dist_eq_norm,← square_sub hm hn]
  apply lt_of_le_of_lt (square_sup (hm.sub hn) ha.le
    (div_pos (half_pos hε) hp).le ?_) (by rw [mul_div_cancel₀ _ hp.ne']; exact half_lt_self hε)
  intro z hz
  rw [Pi.sub_apply,← dist_eq_norm]
  exact (hd (s,z) ⟨hs,hz⟩ (t,z) ⟨ht,hz⟩
    (by rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg])).le

theorem solve_jet (ha : a ∈ Ioo 0 R) {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T))
    {j : ℕ} (hj : j < 4) :
    Joint T a (fun t => dz j (solve (f t))) := by
  obtain ⟨C,hC,h⟩ := local_bound ha hj
  intro p hp
  let J := Icc 0 T ×ˢ Icc a R
  have hx : ContinuousOn (fun p : ℝ × ℝ => f p.1) J :=
    hf.comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have hz : Joint T a (fun _ => dz j (solve (f p.1))) := space ((solve_in _).cts ha hj)
  have hd := (((hx p hp).sub_const (f p.1)).norm.const_mul C).add
    ((hz p hp).sub_const (dz j (solve (f p.1)) p.2)).norm
  rw [sub_self,norm_zero,mul_zero,sub_self,norm_zero,zero_add] at hd
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
  · exact .of_forall fun _ => dist_nonneg
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hm := Icc_subset_Ioc ha.1 le_rfl hr.2
  have he := h _ (solve_in (f r.1 - f p.1)) r.2 hr.2
  rw [solve_B] at he
  change ‖inverseJet j hj r.2 hm (f r.1 - f p.1)‖ ≤ _ at he
  rw [map_sub] at he
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (dz j (solve (f p.1)) r.2) _).trans
    (add_le_add he le_rfl)

end Joint
end ThinFilm
