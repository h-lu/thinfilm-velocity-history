module

public import Solution.Graph.Frame

/-! Calculus for the coefficients on compact intervals separated from zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b : ℝ} {p q u v : Profile}

theorem HOne.mul (h : HOne a b u p) (k : HOne a b v q) (hab : a ≤ b) :
    HOne a b (u*v) (p*v + u*q) := by
  have hp : MemLp (p*v) 2 (dx a b) :=
    h.mem.mul (memLp_infty_cts (k.cts hab))
  have hq : MemLp (u*q) 2 (dx a b) :=
    (memLp_infty_cts (h.cts hab)).mul k.mem
  refine ⟨h.ac.smul k.ac, ?_, hp.add hq⟩
  filter_upwards [h.diff,k.diff] with x hx hx'
  exact hx.mul hx'

theorem HOne.change (h : HOne a b u p) (he : p =ᵐ[dx a b] q) : HOne a b u q := by
  refine ⟨h.ac, ?_, h.mem.ae_eq he⟩
  filter_upwards [h.diff, he] with z hz hz'
  exact hz.congr_deriv hz'

theorem HOne.smooth (hab : a ≤ b) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt u (p x) x) : HOne a b u p := by
  rcases hab.eq_or_lt with rfl|h
  · have ht : HOne a a u (spatialJet a a u 1) := by
      refine ⟨?_, ?_, ?_⟩
      · apply ContDiffOn.absolutelyContinuousOnInterval
        rwa [uIcc_of_le le_rfl]
      · simp [dx]
      · simp [dx]
    exact ht.change (by simp [dx, Filter.EventuallyEq])
  · have ht := sobolev_of_smooth h hu
    have hk : HOne a b u (spatialJet a b u 1) :=
      ⟨ht.absCont (by decide), ht.ae_first (by decide), ht.2.2.2 _ le_rfl⟩
    apply hk.change
    filter_upwards [dx_ae _ _, hk.diff] with x hx hx'
    exact hx'.unique (hd x hx)

namespace Modes

theorem wave_c1 (ha : a ∈ Ioo 0 R) :
    ContDiffOn ℝ 1 wave (Icc a R) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((Airy.smooth.mono (Icc_subset_Ioc ha.1 le_rfl)).of_le (by simp))

theorem jet_c1 (ha : a ∈ Ioo 0 R) (j : ℕ) :
    ContDiffOn ℝ 1 (dz j H) (Icc a R) := by
  have h : ContDiffOn ℝ (j + 1 : ℕ) H (Ioc 0 R) := Airy.smooth.of_le (by simp)
  have ht := ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
    (uniqueDiffOn_Ioc _ _)).mp h).2
  apply (ht.mono (Icc_subset_Ioc ha.1 le_rfl)).congr
  intro x hx
  apply jet_set
  filter_upwards [eventually_gt_nhds (ha.1.trans_le hx.1)] with y hy
  exact (iff_of_true hy.le hy).and Iff.rfl

theorem coord_link (ha : a ∈ Ioo 0 R) : HOne a R coord (fun _ => 1) := by
  apply HOne.smooth ha.2.le Complex.ofRealCLM.contDiff.contDiffOn
  intro x _
  exact Complex.ofRealCLM.hasDerivAt.congr_deriv (by simp)

theorem wave_link (ha : a ∈ Ioo 0 R) : HOne a R wave slope :=
  HOne.smooth ha.2.le (wave_c1 ha) fun _ hx =>
    (H_deriv ⟨ha.1.trans hx.1, hx.2⟩).ofReal_comp

theorem slope_link (ha : a ∈ Ioo 0 R) : HOne a R slope curve :=
  HOne.smooth ha.2.le (Complex.ofRealCLM.contDiff.comp_contDiffOn (jet_c1 ha 1)) fun _ hx =>
    (H_deriv₂ ⟨ha.1.trans hx.1, hx.2⟩).ofReal_comp

theorem curve_link (ha : a ∈ Ioo 0 R) :
    HOne a R curve (fun z => 1 / wave z ^ 2) := by
  apply HOne.smooth ha.2.le (Complex.ofRealCLM.contDiff.comp_contDiffOn (jet_c1 ha 2))
  intro z hz
  have h : z ∈ Ioo 0 R := ⟨ha.1.trans hz.1, hz.2⟩
  apply (H_deriv₃ h).ofReal_comp.congr_deriv
  have he : dz 3 H z = 1 / H z ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ (wave_pos h).ne'), mul_comm]
    exact wave_eq (Ioo_subset_Ioc_self h)
  rw [he, wave]
  push_cast
  rfl

theorem reciprocal_link (ha : a ∈ Ioo 0 R) :
    HOne a R wave⁻¹ (fun z => -slope z / wave z ^ 2) := by
  apply HOne.smooth ha.2.le ((wave_c1 ha).inv
    (fun _ hz => wave_complex_ne (Icc_subset_Ioc ha.1 le_rfl hz)))
  intro z hz
  have h : z ∈ Ioo 0 R := ⟨ha.1.trans hz.1, hz.2⟩
  have h' : HasDerivAt wave (slope z) z := (H_deriv h).ofReal_comp
  exact h'.inv (wave_complex_ne (Ioo_subset_Ioc_self h))

end Modes
end ThinFilm
