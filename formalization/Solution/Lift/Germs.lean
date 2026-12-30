module

public import Solution.Lift.Wave

/-! The two constant germs in §3.1. Derivatives at the moving cut are
one-sided. No extension of the cutoff beyond the film is needed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

variable {z : ℝ} {p : Setting}

theorem dz_Ioc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ)
    (f : ℝ → F) (hz : 0 < z) :
    dz j f z = iteratedDerivWithin j f (Ioc 0 R) z := by
  apply jet_set
  filter_upwards [eventually_gt_nhds hz] with y hy
  exact (iff_of_true hy.le hy).and Iff.rfl

theorem jet_real_cast {s : Set ℝ} {f : ℝ → ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) (hz : z ∈ s) :
    iteratedDerivWithin j (fun r => (f r : ℂ)) s z = ↑(iteratedDerivWithin j f s z) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ']
    obtain ⟨h,h'⟩ := (contDiffOn_infty_iff_derivWithin hs).mp hf
    refine Eq.trans ?_ (ih h')
    apply iteratedDerivWithin_congr _ hz
    exact fun _ hx => (h _ hx).hasDerivWithinAt.ofReal_comp.derivWithin (hs _ hx)

theorem wave_dz (j : ℕ) (hz : z ∈ Ioc 0 R) : dz j wave z = ↑(dz j H z) := by
  rw [dz_Ioc j _ hz.1, dz_Ioc j H hz.1]
  exact jet_real_cast (uniqueDiffOn_Ioc _ _) Airy.smooth j hz

namespace Lift

theorem smooth (hp : p.Valid) : ContDiffOn ℝ ∞ (liftP p) (Ioc 0 R) := by
  rw [as_product]
  apply ((cut_smooth hp).mono Ioc_subset_Icc_self).mul
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ioc _ _)]
  have h (x : ℝ) (hx : x ∈ Ioc 0 R) :=
    (mass_has (Ioc_subset_Icc_self hx)).mono Ioc_subset_Icc_self
  refine ⟨fun x hx => (h x hx).differentiableWithinAt, ?_⟩
  have hw : ContDiffOn ℝ ∞ wave (Ioc 0 R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn Airy.smooth
  exact hw.congr fun x hx => (h x hx).derivWithin (uniqueDiffOn_Ioc _ _ x hx)

theorem jet_cts (hp : p.Valid) (n : ℕ) :
    ContinuousOn (dz n (liftP p)) (Ioc 0 R) :=
  ((smooth hp).continuousOn_iteratedDerivWithin (m := n) (by simp)
    (uniqueDiffOn_Ioc _ _)).congr fun _ hz => dz_Ioc _ _ hz.1

theorem left (hp : p.Valid) : liftP p =ᶠ[𝓝[Icc 0 R] 0] mass := by
  rw [as_product]
  filter_upwards [hp.2.2.2.1] with z hz
  simp [cut,hz]

theorem right (hp : p.Valid) : liftP p =ᶠ[𝓝[Icc 0 R] R] (fun _ => 0) := by
  rw [as_product]
  filter_upwards [hp.2.2.2.2] with z hz
  simp [cut,hz]

theorem mass_first (hz : z ∈ Icc 0 R) : dz 1 mass z = wave z := by
  rw [dz, iteratedDerivWithin_one]
  exact (mass_has hz).derivWithin (uniqueDiffOn_Icc length_pos _ hz)

theorem mass_jet (j : ℕ) (hz : z ∈ Icc 0 R) : dz (j+1) mass z = dz j wave z := by
  rw [dz, iteratedDerivWithin_succ']
  apply iteratedDerivWithin_congr _ hz
  intro x hx
  exact (mass_has hx).derivWithin (uniqueDiffOn_Icc length_pos _ hx)

theorem right_jet (hp : p.Valid) (j : ℕ) : dz j (liftP p) R = 0 := by
  have h := right hp
  rw [dz, h.iteratedDerivWithin_eq (h.eq_of_nhdsWithin (right_mem_Icc.mpr length_pos.le))]
  simp

theorem admissible (hp : p.Valid) : InV (liftP p) := by
  have h := left hp
  have he := h.eq_of_nhdsWithin (left_mem_Icc.mpr length_pos.le)
  refine ⟨regular hp, he.trans (by simp [mass]), ?_,
    (right hp).eq_of_nhdsWithin (right_mem_Icc.mpr length_pos.le)⟩
  rw [dz, h.iteratedDerivWithin_eq he]
  exact (mass_first (left_mem_Icc.mpr length_pos.le)).trans (by simp [wave,edge_zero])

theorem left_jet (hp : p.Valid) (j : ℕ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), dz (j+1) (liftP p) z = ↑(dz j H z) := by
  have h := (left hp).iteratedDerivWithin (j+1)
  filter_upwards [Ioc_mem_nhdsGT length_pos, h.filter_mono
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT length_pos))] with x hx he
  exact he.trans ((mass_jet _ (Ioc_subset_Icc_self hx)).trans (wave_dz j hx))

end ThinFilm.Lift
