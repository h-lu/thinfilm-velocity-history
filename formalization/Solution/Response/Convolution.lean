module

public import Solution.Response.Primitive

/-! Integrals on the control interval. All the lags are positive even
at the first observation, so every power needed below is integrable. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Variation
open Sector Orbit

variable {p : Setting} {η : Profile} {s t : ℝ} (hp : p.Valid)

def mix {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (p : Setting) (η : Profile) (t : ℝ) (f : ℝ → F) :=
  ∫ s, η s • f (t-s) ∂dx p.w.a p.w.b

include hp

theorem lag (ht : t ∈ p.w.observe) (hs : s ∈ Icc p.w.a p.w.b) : 0 < t-s :=
  sub_pos.mpr ((hs.2.trans_lt hp.1.2.2.2.1).trans_le ht.1)

variable (hη : Input p η) (ht : t ∈ p.w.observe)
include ht

theorem mix_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (η : Profile) {f g : ℝ → F} (he : ∀ r > 0, f r = g r) :
    mix p η t f = mix p η t g := by
  apply integral_congr_ae
  filter_upwards [dx_ae p.w.a p.w.b] with s hs
  rw [he _ (lag hp ht (Ioo_subset_Icc_self hs))]

include hη

theorem mix_int {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℝ → F}
    (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun s => η s • f (t-s)) (dx p.w.a p.w.b) :=
  cts_dx ((hη.1.1.continuousOn.mono hp.1.span).smul
    (hf.comp (continuousOn_const.sub continuousOn_id) (fun _ hs => lag hp ht hs)))

theorem commute {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : X →L[ℂ] F) {f : ℝ → X} {g : ℝ → F}
    (hf : ContinuousOn f (Ioi 0)) (he : ∀ r > 0, L (f r) = g r) :
    L (mix p η t f) = mix p η t g := by
  rw [mix,← L.integral_comp_comm (mix_int hp hη ht hf),mix]
  apply integral_congr_ae
  filter_upwards [dx_ae p.w.a p.w.b] with s hs
  rw [map_smul,he _ (lag hp ht (Ioo_subset_Icc_self hs))]

theorem mix_lower {f : ℝ → X} (hf : Propagates f) :
    inverseX (mix p η t (raised f)) = mix p η t f :=
  commute hp hη ht inverseX hf.raise.analytic.continuousOn (fun _ h => hf.lower h)

theorem pivot_mix : pivot (Y hp η) t = mix p η t path := by
  apply inverseX_injective
  rw [integrated hp hη ht]
  exact (commute hp hη ht inverseX (g := fun s => S s seed) propagates.analytic.continuousOn
    (fun r hr => by rw [path,← op_eval,SD hr])).symm

def flux (p : Setting) (η : Profile) (t : ℝ) :=
  solve (mix p η t (raised (raised path)))

theorem flux_mix : inX (flux p η t) = mix p η t (raised path) := by
  rw [flux,solve_inX,mix_lower hp hη ht propagates.raise]

theorem graph_data : DoubleGraph (Y hp η t) (flux p η t) := by
  have hy : InD (Y hp η t) := by rw [Y_obs hp hη ht]; exact Z_dom hp η (hp.1.tail ht)
  refine ⟨hy,solve_in _,inverseX_injective ?_⟩
  rw [hy.inverse,flux_mix hp hη ht,mix_lower hp hη ht propagates]
  exact pivot_mix hp hη ht

end ThinFilm.Variation
