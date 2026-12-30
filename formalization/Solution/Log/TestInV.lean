module

public import Solution.Log.TrialNorm

/-! Boundary conditions and the exact pairing with the singular input. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy Modes

def jetTwo (u v w : Profile) : ℕ → Profile
  | 0 => u
  | 1 => v
  | _ => w

theorem two_links {a b : ℝ} {u v w : Profile} (hu : HOne a b u v) (hv : HOne a b v w) :
    SpatialChain 2 a b (jetTwo u v w) := by
  have he : ∀ j < 2, HOne a b (jetTwo u v w j) (jetTwo u v w (j+1)) := by
    intro j hj
    interval_cases j
    · exact hu
    · exact hv
  exact ⟨fun j hj => (he _ hj).ac, fun j hj => (he _ hj).diff, hv.mem⟩

theorem InV.of_links {u v w : Profile} (hu : HOne 0 R u v) (hv : HOne 0 R v w)
    (hx : u 0 = 0) (hs : v 0 = 0) (hr : u R = 0) :
    InV u ∧ dz 2 u =ᵐ[dx 0 R] w := by
  have h := two_links hu hv
  have he : EqOn u (jetTwo u v w 0) (Icc 0 R) := fun _ _ => rfl
  exact ⟨⟨h.sobolev length_pos he, hx, (h.eq length_pos he (show 1 < 2 by decide)
    (left_mem_Icc.mpr length_pos.le)).trans hs, hr⟩, h.ae length_pos he le_rfl⟩

namespace LogTest

variable {δ b : ℝ}

def test (δ : ℝ) := complexify (trial δ)

theorem test_data (hd : 0 < δ) (hi : Integrable (fun z => curveT δ z^2) (dx 0 R)) :
    InV (test δ) ∧ ‖second (test δ)‖^2 = ∫ z, curveT δ z^2 ∂dx 0 R := by
  have hs : ContinuousOn (complexify (slopeT δ)) (Icc 0 R) :=
    Complex.continuous_ofReal.comp_continuousOn (slope_cts hd)
  have hm : MemLp (complexify (curveT δ)) 2 (dx 0 R) := by
    have ht : ContinuousOn (complexify (curveT δ)) (Ioo 0 R) :=
      Complex.continuous_ofReal.comp_continuousOn ((curve_cts hd).mono Ioo_subset_Ioc_self)
    apply (memLp_two_iff_integrable_sq_norm (ht.aestronglyMeasurable measurableSet_Ioo)).mpr
    simpa only [dx, complexify, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hi
  have h₀ : HOne 0 R (test δ) (complexify (slopeT δ)) :=
    HOne.of_interior length_pos.le (Complex.continuous_ofReal.comp_continuousOn (trial_cts hd))
      (fun _ hz => (trial_deriv hd hz).ofReal_comp) (memLp_cts hs)
  have h₁ : HOne 0 R (complexify (slopeT δ)) (complexify (curveT δ)) := HOne.of_interior length_pos.le hs
    (fun _ hz => (slope_deriv hd hz).ofReal_comp) hm
  obtain ⟨hv,he⟩ := InV.of_links h₀ h₁ (by simp [test, complexify, trial, edge_zero])
    (by simp [complexify, slopeT, edge_zero]) (by simp [test, complexify, trial, gap])
  refine ⟨hv,?_⟩
  rw [second, square_congr hv.curve_mem he, square_norm_sq hm]
  simp only [complexify, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem test_bound (h : Zone b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo 0 b, InV (test δ) ∧
      ‖second (test δ)‖ ≤ C * K δ^2 / √δ := by
  obtain ⟨M,hM,hm⟩ := curve_estimate h
  refine ⟨√M,by positivity,fun δ hd => ?_⟩
  have ht := hm δ hd
  obtain ⟨hv,he⟩ := test_data hd.1 ht.1
  refine ⟨hv,?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), he, div_pow, mul_pow, Real.sq_sqrt hM.le,
    Real.sq_sqrt hd.1.le, ← pow_mul]
  exact ht.2

def mass (δ : ℝ) := Real.log (R+δ) - Real.log δ - R/(R+δ)

theorem gap_integral (hd : 0 < δ) : (∫ z, gap δ z ∂dx 0 R) = mass δ := by
  let P := fun x : ℝ => Real.log (x+δ) - x / (R+δ)
  have hp (z : ℝ) (hz : z ∈ uIcc 0 R) : HasDerivAt P (gap δ z) z := by
    rw [uIcc_of_le length_pos.le] at hz
    have h := add_pos_of_nonneg_of_pos hz.1 hd
    apply ((((hasDerivAt_id' z).add_const δ).log h.ne').sub
      ((hasDerivAt_id' z).div_const (R+δ))).congr_deriv
    simp only [gap, one_div]
  rw [← integral_dx length_pos.le, intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    ((gap_cts hd).intervalIntegrable_of_Icc length_pos.le)]
  simp only [P, mass, zero_add, zero_div, sub_zero]
  ring

theorem test_pair (hd : 0 < δ) : wavePair (test δ) = (mass δ : ℂ) := by
  rw [← gap_integral hd, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [dx_ae 0 R] with z hz
  have hn := wave_complex_ne (Ioo_subset_Ioc_self hz)
  simp only [test, complexify, trial, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

end ThinFilm.LogTest
