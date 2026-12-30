module

public import Solution.Regular.Local

/-! The two moving endpoints, the fixed slope at the cut, and the
interior pointwise evolution in the translating frame. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {t z : ℝ}

theorem Input.continuous {f : Profile} (h : Input p f) (hp : p.Valid) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s ∈ Icc p.w.a p.w.b
  · exact h.1.1.continuousOn.continuousAt (Icc_mem_nhds (hp.1.2.1.trans_le hs.1)
      (hs.2.trans_lt (hp.1.2.2.2.1.trans hp.1.2.2.2.2)))
  have he : f =ᶠ[𝓝 s] (fun _ => 0) :=
    (isClosed_Icc.isOpen_compl.eventually_mem hs).mono fun _ hz => h.vanishes hz
  exact continuousAt_const.congr he.symm

theorem Input.real_continuous (h : Input p (complexify u)) (hp : p.Valid) : Continuous u :=
  Complex.reCLM.continuous.comp (h.continuous hp)

theorem Input.position_d (h : Input p (complexify u)) (hp : p.Valid) (s : ℝ) :
    HasDerivAt (position u) (1 + u s) s := by
  have hc := (h.real_continuous hp).const_add 1
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem height_at_rest {f : Profile} {W : Field} (he : EqOn (excess p f W t) 0 (Icc 0 R)) :
    EqOn (height p f W t) Modes.wave (Icc 0 R) := by
  intro z hz
  rw [height,dz_congr 1 he hz]
  simp [dz,Modes.wave]

namespace Implicit.Physical

variable {y : Param hp} (h : Physical hp u y)
include h

theorem initial : EqOn (Hreal hp u y 0) H (Icc 0 R) := by
  intro z hz
  rw [Hreal,Ht,height_at_rest h.toFits.Y_start hz]
  rfl

theorem slope (ht : t ∈ p.w.times) :
    HasDerivWithinAt (Hreal hp u y t) (dz 1 H R) (Icc 0 R) R := by
  obtain ⟨a,ha,haR⟩ := exists_between length_pos
  have ha' : a ∈ Ioo 0 R := ⟨ha,haR⟩
  have hd := (h.toFits.ht_link ht ha' (show 0 < 3 by decide)).point
    ((h.toFits.h_joint ha' (show 1 < 3 by decide)).slice ht) ⟨haR,le_rfl⟩
  have hr : R ∈ Ioc 0 R := right_mem_Ioc.mpr length_pos
  have he : dz 1 (Ht hp (complexify u) y t) R = ↑(dz 1 H R) := by
    have hw := (W_mem hp y).1.dom ht
    rw [Ht,h.toFits.ht_eq ht,Lift.spatial_eq hp _ hw (by decide) hr,Lift.spatial,
      Pi.add_apply,Pi.add_apply,Pi.smul_apply,Lift.right_jet hp,smul_zero,zero_add,
      hw.2.2.1,add_zero,wave_dz _ hr]
  simp only [zero_add,he] at hd
  simp only [dz,iteratedDerivWithin_zero] at hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd

theorem evolution (ht : t ∈ p.w.times) (hz : z ∈ Ioo 0 R) :
    HasDerivAt (Qreal hp y t) (dz 1 (Qreal hp y t) z) z ∧
    HasDerivWithinAt (fun r => Hreal hp u y r z) (-dz 1 (Qreal hp y t) z) p.w.times t := by
  have hz' := Ioo_subset_Icc_self hz
  have hd := (q_sobolev hp y t).2.1 0 (by decide) (by decide) z hz'
  rw [iteratedDerivWithin_zero] at hd
  refine ⟨hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2),?_⟩
  rw [q_first hp y t hz',← Complex.neg_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h.toFits.height_d ht hz')

theorem film : Film p.w u (Hreal hp u y) (Qreal hp y) := by
  refine ⟨h.regular,h.initial,by simp [position],fun t ht => ?_⟩
  have hd := h.data.position_d hp t
  refine ⟨h.speed ht,hd,hd.add_const R,?_,?_,?_,h.slope ht,fun _ hz => h.lower ht hz,
    fun _ hz => h.real_flux ht hz,fun _ hz => h.evolution ht hz⟩
  · simp [Hreal,Ht,height,edge_zero,(h.toFits.Y_mem ht).2.2.1]
  · simp [Qreal,(q_in hp y t).2.1]
  · simp [Qreal,(q_in hp y t).2.2.2]

end Implicit.Physical
end ThinFilm
