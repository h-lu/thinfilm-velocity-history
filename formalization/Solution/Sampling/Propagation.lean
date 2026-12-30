module

public import Solution.Sampling.Distinguish

/-! After T the first variation evolves by the homogeneous semigroup.
Consequently a nonzero linearized reading forces a nonzero terminal
slope in unweighted L², also for zero delay. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Sector Orbit Airy Modes

variable {p : Setting} (hp : p.Valid) {η : Profile} (hη : Input p η) {d b : ℝ}
  (ht : p.w.T + d ∈ p.w.observe)
include hη ht

theorem homogeneous :
    pivot (Y hp η) (p.w.T + d) = S d (pivot (Y hp η) p.w.T) := by
  have hd : 0 ≤ d := by linarith [ht.1]
  rcases hd.eq_or_lt with hd|hd
  · rw [← hd,add_zero,S_zero,one_apply_eq_self]
  rw [pivot_mix hp hη ht,pivot_mix hp hη hp.1.observedT,
    commute hp hη hp.1.observedT (S d) (g := fun r => path (d + r))
      propagates.analytic.continuousOn (fun _ hr => (propagates _ hd _ hr).symm)]
  apply integral_congr_ae
  filter_upwards with s
  rw [show p.w.T + d - s = d + (p.w.T - s) by ring]

theorem after_zero (hb : Zone b) (h₀ : pivot (Y hp η) p.w.T = 0) :
    (Edge.trace hp b).linear η (p.w.T + d) = 0 := by
  have hh := homogeneous hp hη ht
  rw [h₀,map_zero,← inX_zero] at hh
  have he := (Y_mem hp η (hp.1.tail ht)).ext_X InV.zero hh
  apply tendsto_nhds_unique (Edge.linear_mass hp hb hη ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [wet_eventually] with z hz
  change 0 = scaled (Y hp η (p.w.T+d)) z
  rw [scaled,dz_congr 1 he (Ioo_subset_Icc_self hz)]
  simp [dz]

omit hη ht in
theorem zero_by_level {v : Profile} (hv : InV v) (hz : level 1 (inV v) = 0) :
    inX v = 0 := by
  rw [hv.level_eq 1 (by decide)] at hz
  have hs : dz 1 v =ᵐ[dx 0 R] dz 1 (0:Profile) := by
    apply (square_ae hv.slope_mem).symm.trans
    rw [hz]
    simpa [dz] using Lp.coeFn_zero ℂ 2 (dx 0 R)
  have he := hv.by_slope InV.zero
    (eqOn_of_dx_eq length_pos hv.slope_cts InV.zero.slope_cts hs)
  rw [inX_congr hv.memX ((dx_ae 0 R).mono fun _ h => he (Ioo_subset_Icc_self h)),inX_zero]

theorem terminal_ne (hb : Zone b) (hn : ((Edge.trace hp b).linear η (p.w.T+d)).re ≠ 0) :
    level 1 (inV (Edge.Z hp η p.w.T)) ≠ 0 := by
  intro h
  have hz := zero_by_level (Z_dom hp η hp.1.atT).1 h
  have he : pivot (Y hp η) p.w.T = 0 := by
    rw [pivot,Y_obs hp hη hp.1.observedT,hz]
  exact hn (by rw [after_zero hp hη ht hb he,Complex.zero_re])

end ThinFilm.Variation
