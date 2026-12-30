module

public import Solution.Maximal
public import Solution.Logarithmic
public import Solution.Singular

/-! Global H¹ control of H, including the logarithmically steep contact line.
The lifting primitive consequently has two square integrable derivatives. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

variable {a b : ℝ} {u v w : Profile}

theorem HOne.chain₂ (h : HOne a b u v) (k : HOne a b v w) :
    SpatialChain 2 a b (fun j => if j = 0 then u else if j = 1 then v else w) := by
  refine ⟨?_, ?_, k.mem⟩
  · intro j hj
    interval_cases j
    · exact h.ac
    · exact k.ac
  · intro j hj
    interval_cases j
    · exact h.diff
    · exact k.diff

theorem HOne.product₂ {r s t : Profile} (h : HOne a b u v) (k : HOne a b v w)
    (g : HOne a b r s) (l : HOne a b s t) (hab : a < b) :
    Sobolev 2 a b (u*r) :=
  ((h.mul g hab.le).chain₂ ((k.mul g hab.le).add (h.mul l hab.le))).sobolev hab
    (fun _ _ => rfl)

namespace Lift

theorem slope_lp : MemLp Modes.slope 2 (dx 0 R) := by
  obtain ⟨c,h⟩ := eventually_zone.exists
  have hc : ContinuousOn Modes.slope (Ioc 0 R) :=
    Complex.continuous_ofReal.comp_continuousOn (wave_jet_cts 1)
  have hmeas : AEStronglyMeasurable Modes.slope (dx 0 R) :=
    (hc.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  apply dx_glue (Ioo_subset_Icc_self h.size.film) _
    (memLp_cts (hc.mono (Icc_subset_Ioc h.1 le_rfl))).norm.integrable_sq
  apply ((dx_power_K h (show 2 ≤ 7 by decide)).1.const_mul 4).mono'
    (((hmeas.mono_measure (dx_le le_rfl h.size.film.2.le)).norm).pow 2)
  filter_upwards [dx_ae 0 c] with z hz
  have hs := h.2 _ (Ioo_subset_Ioc_self hz)
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Modes.slope, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hs.slopeLow)]
  exact (pow_le_pow_left₀ (zero_le_one.trans hs.slopeLow) hs.slopeHigh 2).trans_eq (by ring)

theorem wave_cts : ContinuousOn wave (Icc 0 R) :=
  Complex.continuous_ofReal.comp_continuousOn wave_continuous

theorem wave_global : HOne 0 R wave Modes.slope :=
  HOne.of_interior length_pos.le wave_cts (fun _ hz => (H_deriv hz).ofReal_comp) slope_lp

def mass (z : ℝ) : ℂ := ↑(primitive 0 H z : ℝ)

theorem mass_has {z : ℝ} (hz : z ∈ Icc 0 R) :
    HasDerivWithinAt mass (wave z) (Icc 0 R) z :=
  (primitive_deriv wave_continuous hz).ofReal_comp

theorem mass_link : HOne 0 R mass wave :=
  HOne.of_interior length_pos.le (fun _ hz => (mass_has hz).continuousWithinAt)
    (fun _ hz => (mass_has (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
    (memLp_cts wave_cts)

def cut (p : Setting) (z : ℝ) : ℂ := p.χ z

variable {p : Setting}

theorem cut_smooth (hp : p.Valid) : ContDiffOn ℝ ∞ (cut p) (Icc 0 R) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hp.2.2.1

theorem as_product (p : Setting) : liftP p = cut p * mass := by
  ext1 z
  simp only [liftP, cut, mass, primitive, Complex.ofReal_mul, Pi.mul_apply]

theorem regular (hp : p.Valid) : Sobolev 2 0 R (liftP p) := by
  rw [as_product]
  have h := sobolev_of_smooth (n := 2) length_pos ((cut_smooth hp).of_le (by simp))
  have h₀ := h.link (show 0 < 2 by decide)
  rw [spatialJet_zero] at h₀
  exact h₀.product₂ (h.link (by decide)) mass_link wave_global length_pos

end ThinFilm.Lift
