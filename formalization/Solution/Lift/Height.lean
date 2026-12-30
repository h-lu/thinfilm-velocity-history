module

public import Solution.Lift.Coefficients

/-! Spatial representatives of the lifted height through order three.
No pointwise fourth derivative of an arbitrary D(B) remainder is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy Modes

variable {b z : ℝ} {p : Setting} {f w : Profile}

theorem smooth_link (h : ContDiffOn ℝ ∞ f (Ioc 0 R)) (hb : b ∈ Ioo 0 R) (j : ℕ) :
    HOne b R (dz j f) (dz (j+1) f) := by
  obtain ⟨a,ha,hab⟩ := exists_between hb.1
  have hc := sobolev_of_smooth (n := j+1) (hab.trans hb.2)
    ((h.mono (Icc_subset_Ioc ha le_rfl)).of_le (by simp))
  apply ((hc.link (lt_add_one j)).mono hab.le le_rfl hb.2.le).congr hb.2.le
  · exact fun _ hx => (dz_local _ _ ha (hab.trans_le hx.1)).symm
  · exact (dx_ae _ _).mono fun _ hx => (dz_local _ _ ha (hab.trans hx.1)).symm

namespace Lift

def Y (p : Setting) (a : ℂ) (w : Profile) := a • liftP p + w
def ht (p : Setting) (a : ℂ) (w : Profile) := wave + dz 1 (Y p a w)

def spatial (p : Setting) (a : ℂ) (w : Profile) (j : ℕ) :=
  dz j wave + (a • dz (j+1) (liftP p) + dz (j+1) w)

variable {a : ℂ}

theorem Y_mem (hp : p.Valid) (a : ℂ) (hw : InD w) : InV (Y p a w) :=
  ((admissible hp).smul a).add hw.1

theorem ht_eq (hp : p.Valid) (a : ℂ) (hw : InD w) (hz : z ∈ Icc 0 R) :
    ht p a w z = wave z + (a * dz 1 (liftP p) z + dz 1 w z) := by
  rw [ht, Y, Pi.add_apply, ((admissible hp).smul a).slope_add hw.1 hz, Pi.add_apply,
    (admissible hp).slope_smul a hz]
  rfl

theorem scale_eq (hp : p.Valid) (a : ℂ) (hw : InD w) (hz : z ∈ Ioc 0 R) :
    ht p a w z = wave z * scale p (a,B w) z := by
  have hw' := wave_ne hz
  rw [ht_eq hp _ hw (Ioc_subset_Icc_self hz)]
  simp only [scale,mult,ratio,numerator,delta,dz_congr 1 hw.solve_eq (Ioc_subset_Icc_self hz)]
  field_simp
  ring

theorem ratio_eq (hp : p.Valid) (a : ℂ) (hw : InD w) (hz : z ∈ Ioc 0 R) :
    ht p a w z / wave z - 1 = mult p (a,B w) z := by
  rw [scale_eq hp _ hw hz,scale,mul_div_cancel_left₀ _ (wave_ne hz),add_sub_cancel_left]

theorem spatial_link (hp : p.Valid) (a : ℂ) (hw : InD w) (hb : b ∈ Ioo 0 R)
    {j : ℕ} (hj : j < 3) :
    HOne b R (spatial p a w j) (spatial p a w (j+1)) :=
  (smooth_link (Complex.ofRealCLM.contDiff.comp_contDiffOn Airy.smooth) hb j).add
    (((smooth_link (smooth hp) hb (j+1)).smul a).add (hw.link hb (by omega)))

theorem chain (hp : p.Valid) (a : ℂ) (hw : InD w) (hb : b ∈ Ioo 0 R) :
    SpatialChain 3 b R (spatial p a w) :=
  ⟨fun _ hj => (spatial_link hp a hw hb hj).ac,
    fun _ hj => (spatial_link hp a hw hb hj).diff,
    (spatial_link hp a hw hb (show 2 < 3 by decide)).mem⟩

theorem spatial_zero (hp : p.Valid) (a : ℂ) (hw : InD w) (hb : 0 ≤ b) :
    EqOn (ht p a w) (spatial p a w 0) (Icc b R) := by
  intro z hz
  rw [ht_eq hp _ hw (Icc_subset_Icc hb le_rfl hz)]
  simp [spatial,dz]

theorem spatial_eq (hp : p.Valid) (a : ℂ) (hw : InD w) {j : ℕ} (hj : j < 3) :
    EqOn (dz j (ht p a w)) (spatial p a w j) (Ioc 0 R) := by
  intro z hz
  obtain ⟨b,hb,hbz⟩ := exists_between hz.1
  rw [dz_local _ _ hb hbz]
  exact (chain hp a hw ⟨hb,hbz.trans_le hz.2⟩).eq (hbz.trans_le hz.2)
    (spatial_zero hp a hw hb.le) hj ⟨hbz.le,hz.2⟩

theorem third_ae (hp : p.Valid) (a : ℂ) (hw : InD w) :
    dz 3 (ht p a w) =ᵐ[dx 0 R] spatial p a w 3 := by
  apply dx_local_ae
  intro b hb
  exact (local_jet_ae hb _ _).trans
    ((chain hp a hw hb).ae hb.2 (spatial_zero hp a hw hb.1.le) le_rfl)

end Lift
end ThinFilm
