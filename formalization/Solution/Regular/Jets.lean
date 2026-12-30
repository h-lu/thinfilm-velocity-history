module

public import Solution.Regular.Joint

/-! On compact subintervals the same graph estimate controls the jets of
the excess mass and of its time derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Airy Modes Curve

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {t z a : ℝ}

theorem Y_jet (hp : p.Valid) (s : ℂ) {w : Profile} (hw : InD w)
    {j : ℕ} (hj : j < 4) (hz : z ∈ Ioc 0 R) :
    dz j (Lift.Y p s w) z = s * dz j (liftP p) z + dz j w z := by
  obtain ⟨c,hc,hcz⟩ := exists_between hz.1
  have hc' : c ∈ Ioo 0 R := ⟨hc,hcz.trans_le hz.2⟩
  have h := sobolev_of_smooth (n := 4) hc'.2
    (((Lift.smooth hp).mono (Icc_subset_Ioc hc le_rfl)).of_le (by simp))
  have hx : z ∈ Icc c R := ⟨hcz.le,hz.2⟩
  rw [Lift.Y,dz_local j _ hc hcz,dz_local j _ hc hcz,dz_local j _ hc hcz]
  exact ((h.smul s hc'.2).add_jet (hw.2.1 _ hc') hc'.2 hj hx).trans
    (congrArg (· + _) (h.smul_jet s hc'.2 hj hx))

theorem q_Y (hp : p.Valid) (y : Param hp) (t : ℝ) :
    EqOn (q hp y t) (Lift.Y p (-(ev t (tangent hp y)).1)
      (solve (-(ev t (tangent hp y)).2))) (Icc 0 R) := by
  generalize he : ev t (tangent hp y) = x
  have hh := (Lift.Y_mem hp (-x.1) (solve_in (-x.2))).profile
  rw [Lift.Y,((Lift.admissible hp).smul _).inV_add (solve_in _).1,
    (Lift.admissible hp).inV_smul,solve,inV_profileV,map_neg,neg_smul x.1 (inV (liftP p)),← neg_add] at hh
  rw [q,he,Lift.Y,solve,map_neg]
  exact hh

theorem q_joint (hp : p.Valid) (y : Param hp) (ha : a ∈ Ioo 0 R) {j : ℕ} (hj : j < 4) :
    Joint p.w.τ a (fun t => dz j (q hp y t)) := by
  have hv : ContinuousOn (fun t => ev t (tangent hp y)) p.w.times :=
    (data (tangent hp y)).1.1.continuousOn
  have h₁ := Joint.time (a := a) hv.fst.neg
  have h₂ := Joint.space (T := p.w.τ) ((Lift.jet_cts hp j).mono (Icc_subset_Ioc ha.1 le_rfl))
  have h₃ := Joint.solve_jet ha hv.snd.neg hj
  apply ((h₁.mul h₂).add h₃).congr
  intro t _ z hz
  rw [dz_congr j (q_Y hp y t) (Icc_subset_Icc ha.1.le le_rfl hz)]
  exact (Y_jet hp _ (solve_in _) hj (Icc_subset_Ioc ha.1 le_rfl hz)).symm

theorem Fits.h_joint (h : Fits hp u y) (ha : a ∈ Ioo 0 R) {j : ℕ} (hj : j < 3) :
    Joint p.w.τ a (fun t => dz j (Ht hp u y t)) := by
  have hw := (W_mem hp y).1
  have hv : ContinuousOn (fun t => ev t (base hp y)) p.w.times :=
    (Curve.data (base hp y)).1.1.continuousOn
  have hc : ContinuousOn (dz j wave) (Ioc 0 R) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn (wave_jet_cts j)).congr fun _ hz => wave_dz _ hz
  have h₀ := Joint.space (T := p.w.τ) (hc.mono (Icc_subset_Ioc ha.1 le_rfl))
  have h₁ := Joint.time (a := a) hv
  have h₂ := Joint.space (T := p.w.τ) ((Lift.jet_cts hp (j+1)).mono (Icc_subset_Ioc ha.1 le_rfl))
  have h₃ := Joint.solve_jet ha (hw.Bw_holder hp).1.1.continuousOn (Nat.succ_lt_succ hj)
  apply (h₀.add ((h₁.mul h₂).add h₃)).congr
  intro t ht z hz
  rw [Ht,h.ht_eq ht,Lift.spatial_eq hp _ (hw.dom ht) hj (Icc_subset_Ioc ha.1 le_rfl hz),
    Bw]
  dsimp only
  rw [dz_congr _ (hw.dom ht).solve_eq (Icc_subset_Icc ha.1.le le_rfl hz)]
  rfl

end ThinFilm.Implicit
