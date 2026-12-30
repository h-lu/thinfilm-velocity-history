module

public import Solution.Film.Small

/-! The relative flux. The equality is first obtained in X. Local
absolute continuity upgrades it to every point of (0,R], including R. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Curve Airy

theorem HOne.point {a z : ℝ} {f g : Profile} (h : HOne a R f g)
    (hg : ContinuousOn g (Icc a R)) (hz : z ∈ Ioc a R) :
    HasDerivWithinAt f (g z) (Icc 0 R) z := by
  apply (ac_hasDerivWithinAt h.ac h.diff hg (Ioc_subset_Icc_self hz)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hz.1)] with x hx ha using ⟨ha.le,hx.2⟩

namespace Implicit
variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {t z a : ℝ}

namespace Fits
variable (h : Fits hp u y)
include h

theorem qX (ht : t ∈ p.w.times) :
    inX (q hp y t) = inX (flux u (Ht hp u y) t) := by
  have hd := clm_dw embedding (h.Y_d ht)
  rw [map_neg,(q_in hp y t).embedding] at hd
  have he (s : ℝ) (hs : s ∈ p.w.times) :
      embedding (inV (excess p u (W hp y) s)) =
        pivot (W hp y) s + (speedRoot u s - 1) • inX (liftP p) := by
    have hw := (W_mem hp y).1.dom hs
    rw [(h.Y_mem hs).embedding,h.Y_eq hs,Lift.Y,((Lift.admissible hp).smul _).inX_add hw.1,
      (Lift.admissible hp).inX_smul,h.root hs,add_sub_cancel_left,add_comm]
    rfl
  have hk := ((W_mem hp y).1.2.2.has (by decide) ht).add
    (clm_dw (ContinuousLinearMap.toSpanSingleton ℂ (inX (liftP p)))
      (((h.root_d ht).sub_const 1)))
  have h' : HasDerivWithinAt (fun s => embedding (inV (excess p u (W hp y) s))) _ p.w.times t :=
    hk.congr he (he t ht)
  have he' := (hd.derivWithin (hp.ud _ ht)).symm.trans (h'.derivWithin (hp.ud _ ht))
  have hs := (h.solves.2.2 t ht).2
  rw [(h.root_d ht).derivWithin (hp.ud t ht)] at hs
  rw [ContinuousLinearMap.toSpanSingleton_apply] at he'
  rw [← he',neg_add_eq_zero] at hs
  exact hs

theorem q_ae (ht : t ∈ p.w.times) :
    q hp y t =ᵐ[dx 0 R] flux u (Ht hp u y) t :=
  (inX_eq_iff (q_in hp y t).memX (h.solves.2.2 t ht).1).mp (h.qX ht)

theorem ht_cts (ht : t ∈ p.w.times) : ContinuousOn (Ht hp u y t) (Icc 0 R) :=
  Lift.wave_cts.add (h.Y_mem ht).slope_cts

theorem ht_link (ht : t ∈ p.w.times) (ha : a ∈ Ioo 0 R) {j : ℕ} (hj : j < 3) :
    HOne a R (dz j (Ht hp u y t)) (dz (j+1) (Ht hp u y t)) := by
  have hw := (W_mem hp y).1.dom ht
  rw [Ht,h.ht_eq ht]
  apply (Lift.spatial_link hp (ev t (base hp y)) hw ha hj).congr ha.2.le
  · exact fun _ hz => (Lift.spatial_eq hp _ hw hj (Icc_subset_Ioc ha.1 le_rfl hz)).symm
  rcases (show j+1 ≤ 3 from hj).eq_or_lt with hj|hj
  · have he : j = 2 := by omega
    subst j
    exact (Lift.third_ae hp _ hw).symm.filter_mono (ae_mono (dx_le ha.1.le le_rfl))
  · exact (dx_ae _ _).mono fun _ hz =>
      (Lift.spatial_eq hp _ hw hj (Ioo_subset_Ioc_self (Ioo_subset_Ioo ha.1.le le_rfl hz))).symm

end Fits

def third (hp : p.Valid) (u : Profile) (y : Param hp) (t z : ℝ) : ℂ :=
  (q hp y t z + (1+u t)*Ht hp u y t z) / Ht hp u y t z ^ 3

namespace Ready
variable (h : Ready hp u y)
include h

theorem third_cts (ht : t ∈ p.w.times) :
    ContinuousOn (third hp u y t) (Ioc 0 R) := by
  have hc := h.toFits.ht_cts ht
  exact (((q_in hp y t).cts.add (continuousOn_const.mul hc)).mono Ioc_subset_Icc_self).div
    ((hc.mono Ioc_subset_Icc_self).pow 3) fun _ hz => pow_ne_zero _ (h.nonzero ht hz)

theorem third_eq (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    dz 3 (Ht hp u y t) z = third hp u y t z := by
  obtain ⟨a,ha,haz⟩ := exists_between hz.1
  have hl := h.toFits.ht_link ht ⟨ha,haz.trans_le hz.2⟩ (show 2 < 3 by decide)
  have he : dz 3 (Ht hp u y t) =ᵐ[dx a R] third hp u y t := by
    filter_upwards [dx_ae _ _,(h.toFits.q_ae ht).filter_mono (ae_mono (dx_le ha.le le_rfl))]
      with x hx hq
    have hn := h.nonzero ht ⟨ha.trans hx.1,hx.2.le⟩
    rw [third,hq,flux,sub_add_cancel,mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]
  have hd := (hl.change he).point ((h.third_cts ht).mono (Icc_subset_Ioc ha le_rfl)) ⟨haz,hz.2⟩
  rw [dz,iteratedDerivWithin_succ]
  exact hd.derivWithin (uniqueDiffOn_Icc length_pos _ (Ioc_subset_Icc_self hz))

theorem q_eq (ht : t ∈ p.w.times) :
    EqOn (q hp y t) (flux u (Ht hp u y) t) (Ioc 0 R) := by
  intro z hz
  rw [flux,h.third_eq ht hz,third,mul_div_cancel₀ _ (pow_ne_zero 3 (h.nonzero ht hz)),
    add_sub_cancel_right]

end Ready
end Implicit
end ThinFilm
