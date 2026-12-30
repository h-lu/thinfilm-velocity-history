module

public import Solution.Graph.Bounds

/-! Uniform control of local traces on every [a,R], a>0. We recover
the free affine coefficient from its L² norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b z : ℝ} {y v : Profile}

theorem InD.link (hy : InD y) (ha : a ∈ Ioo 0 R) {j : ℕ} (hj : j < 4) :
    HOne a R (dz j y) (dz (j+1) y) := by
  obtain ⟨c,hc,hca⟩ := exists_between ha.1
  have hc' : c ∈ Ioo 0 R := ⟨hc,hca.trans ha.2⟩
  have h := ((hy.2.1 _ hc').link hj).mono hca.le le_rfl ha.2.le
  apply h.congr ha.2.le (fun _ hz => (dz_local j y hc (hca.trans_le hz.1)).symm)
  exact (local_jet_ae hc' _ y).symm.filter_mono (ae_mono (dx_le hca.le le_rfl))

theorem InD.cts (hy : InD y) (ha : a ∈ Ioo 0 R) {j : ℕ} (hj : j < 4) :
    ContinuousOn (dz j y) (Icc a R) := (hy.link ha hj).cts ha.2.le

theorem InD.jet_add (hy : InD y) (hv : InD v) {j : ℕ} (hj : j < 4) :
    EqOn (dz j (y+v)) (dz j y + dz j v) (Ioc 0 R) := by
  intro z hz
  obtain ⟨c,hc,hcz⟩ := exists_between hz.1
  have hc' : c ∈ Ioo 0 R := ⟨hc,hcz.trans_le hz.2⟩
  rw [Pi.add_apply, dz_local j _ hc hcz, dz_local j _ hc hcz, dz_local j _ hc hcz]
  exact (hy.2.1 _ hc').add_jet (hv.2.1 _ hc') hc'.2 hj ⟨hcz.le,hz.2⟩

theorem InD.jet_smul (hy : InD y) (s : ℂ) {j : ℕ} (hj : j < 4) :
    EqOn (dz j (s • y)) (s • dz j y) (Ioc 0 R) := by
  intro z hz
  obtain ⟨c,hc,hcz⟩ := exists_between hz.1
  have hc' : c ∈ Ioo 0 R := ⟨hc,hcz.trans_le hz.2⟩
  rw [Pi.smul_apply, dz_local j _ hc hcz, dz_local j _ hc hcz]
  exact (hy.2.1 _ hc').smul_jet s hc'.2 hj ⟨hcz.le,hz.2⟩

theorem InD.third_link (hy : InD y) (ha : a ∈ Ioo 0 R) :
    HOne a R (dz 3 y) (fourthRhs y (B y)) :=
  (hy.link ha (show 3 < 4 by decide)).congr ha.2.le (fun _ _ => rfl)
    ((hy.rhs rfl).filter_mono (ae_mono (dx_le ha.1.le le_rfl)))

theorem InD.third_eval (hy : InD y) (ha : a ∈ Ioo 0 R) (hz : z ∈ Icc a R) :
    dz 3 y z = dz 3 y R + primitive R (fourthRhs y (B y)) z :=
  (hy.third_link ha).right_value hz

theorem InD.second_eval (hy : InD y) (ha : a ∈ Ioo 0 R) (hz : z ∈ Icc a R) :
    dz 2 y z = bend R (fourthRhs y (B y)) z - dz 3 y R * arm R z := by
  have h := hy.link ha (show 2 < 4 by decide)
  have h₁ := HOne.antideriv_right ha.2.le (fourthRhs_mem hy.1 (B y) ha)
  have h₂ := HOne.antideriv_right ha.2.le (h₁.lp ha.2.le)
  have he := (h.sub (h₂.sub ((arm_link a R).smul (dz 3 y R)))).right_value hz
  have hd : primitive R (dz 3 y - (primitive R (fourthRhs y (B y)) -
      dz 3 y R • (fun _ => (-1 : ℂ)))) z = 0 := by
    rw [primitive, intervalIntegral.integral_symm, integral_dx hz.2,
      ← neg_zero (G := ℂ)]
    congr 1
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := dx z R)]
    apply integral_congr_ae
    filter_upwards [dx_ae z R] with t ht
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy.third_eval ha
      (show t ∈ Icc a R from ⟨hz.1.trans ht.1.le, ht.2.le⟩)]
    ring
  simp only [hd, Pi.sub_apply, Pi.smul_apply, hy.2.2.1, smul_eq_mul, primitive_self,
    arm, sub_self, mul_zero, add_zero] at he
  exact sub_eq_zero.mp he

theorem arm_norm_pos (hab : a < b) : 0 < ‖squareClass (dx a b) (arm b)‖ := by
  rw [norm_pos_iff]
  intro he
  have h : squareClass (dx a b) (arm b) = squareClass (dx a b) (0 : Profile) := by
    rw [he]
    exact Lp.ext ((Lp.coeFn_zero ℂ 2 _).trans (square_ae (f := (0 : Profile)) (memLp_const _)).symm)
  have he' := (square_eq_iff (arm_mem a b) (memLp_const (0:ℂ))).mp h
  have h₀ := eqOn_of_dx_eq hab (arm_cts b).continuousOn continuousOn_const he'
    (left_mem_Icc.mpr hab.le)
  exact hab.ne' (Complex.ofReal_injective (sub_eq_zero.mp h₀))

theorem third_end_bound (ha : a ∈ Ioo 0 R) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, InD y → ‖dz 3 y R‖ ≤ C * ‖B y‖ := by
  obtain ⟨C,hC,h⟩ := fourth_bound ha
  let M := ‖squareClass (dx a R) (arm R)‖
  have hm : 0 < M := arm_norm_pos ha.2
  have hr := sub_pos.mpr ha.2
  refine ⟨((R-a)^2 * C + ‖weakInverse‖) / M, by positivity, fun y hy => ?_⟩
  let g := fourthRhs y (B y)
  have hg : MemLp g 2 (dx a R) := fourthRhs_mem hy.1 (B y) ha
  have hb : MemLp (bend R g) 2 (dx a R) :=
    prim_right_lp ha.2.le (prim_right_lp ha.2.le hg)
  have hd := hy.1.curve_mem.mono_measure (dx_le ha.1.le (le_refl R))
  have he : dz 3 y R • arm R =ᵐ[dx a R] bend R g - dz 2 y := by
    filter_upwards [dx_ae a R] with z hz
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy.second_eval ha (Ioo_subset_Icc_self hz)]
    exact (sub_sub_cancel _ _).symm
  have hn := square_congr ((arm_mem a R).const_smul (dz 3 y R)) he
  rw [square_smul _ (arm_mem ..), square_sub hb hd] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, add_mul, mul_assoc]
  change ‖dz 3 y R‖ * ‖squareClass (dx a R) (arm R)‖ ≤ _
  rw [← norm_smul, hn]
  exact (norm_sub_le _ _).trans (add_le_add
    ((bend_right_norm ha.2.le hg).trans (mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg _)))
    ((square_mono hy.1.curve_mem (dx_le ha.1.le le_rfl)).trans hy.bound))

end ThinFilm
