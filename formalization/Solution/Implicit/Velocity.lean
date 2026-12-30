module

public import Solution.Implicit.Inverse

/-! The two paths BW and its derivative. In particular, taking a time
derivative in graph coordinates does not lose a spatial derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Curve ContinuousLinearMap

variable {p : Setting} {W : Field} {t : ℝ}

def bSlot (j : ℕ) (t : ℝ) : EJets →L[ℂ] X :=
  (snd ℂ X X).comp ((slotL 1 (X × X) j t).comp (fst ℂ _ _))

theorem InE.bSlot₀ (h : InE p W) (ht : t ∈ p.w.times) :
    bSlot 0 t (eJet p W) = B (W t) := by
  change (slot (jet 1 p.α p.w.times (graph W)) 0 t).2 = _
  rw [h.2.1.slot_zero ht]
  rfl

theorem InE.bSlot₁ (h : InE p W) (hp : p.Valid) (ht : t ∈ p.w.times) :
    bSlot 1 t (eJet p W) = derivWithin (Bw W) p.w.times t := by
  change (slot (jet 1 p.α p.w.times (graph W)) 1 t).2 = _
  rw [h.2.1.slot_eq le_rfl ht,iteratedDerivWithin_one]
  exact ((snd ℝ X X).hasFDerivAt.comp_hasDerivWithinAt t
    (h.2.1.has le_rfl ht)).derivWithin (hp.ud t ht) |>.symm

theorem InE.Bw_d (h : InE p W) (hp : p.Valid) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (Bw W) (bSlot 1 t (eJet p W)) p.w.times t := by
  rw [h.bSlot₁ hp ht]
  exact (h.Bw_holder hp).1.has le_rfl ht

theorem InE.Bw_d_holder (h : InE p W) (hp : p.Valid) :
    HolderPath 0 p.α p.w.times (derivWithin (Bw W) p.w.times) ∧
      ‖jet 0 p.α p.w.times (derivWithin (Bw W) p.w.times)‖ ≤ ‖eJet p W‖ := by
  have hv := h.Bw_holder hp
  have h' := hv.1.step hp.ud
  exact ⟨h'.1,h'.2.trans (hv.2.trans (norm_fst_le _))⟩

namespace Implicit
variable (hp : p.Valid)

def vel : PathSpace hp X →L[ℂ] PathSpace hp X :=
  Curve.linear (fullTime hp) (fun x => derivWithin (Bw (sol hp x)) p.w.times) ‖solution hp‖
    (fun x => by
      have h := (sol_data hp x).1.Bw_d_holder hp
      exact ⟨h.1,h.2.trans ((solution hp).le_opNorm x)⟩)
    (fun x y t ht => by
      simp only [← (sol_data hp _).1.bSlot₁ hp ht,← solution_eq,map_add])
    (fun a x t ht => by
      simp only [← (sol_data hp _).1.bSlot₁ hp ht,← solution_eq,map_smul])

theorem eval_vel (x : PathSpace hp X) (ht : t ∈ p.w.times) :
    ev t (vel hp x) = derivWithin (Bw (sol hp x)) p.w.times t := by
  rw [vel,eval_linear _ _ _ _ _ _ _ ht]

@[simp] theorem vel_zero (x : PathSpace hp X) : ev 0 (vel hp x) = 0 := by
  rw [eval_vel hp x hp.initial]
  exact ((sol_data hp x).initial hp).2.2.2

theorem sol_d (x : PathSpace hp X) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (Bw (sol hp x)) (ev t (vel hp x)) p.w.times t := by
  rw [eval_vel hp x ht]
  exact ((sol_data hp x).1.Bw_holder hp).1.has le_rfl ht

def state : PathSpace hp X →L[ℂ] PathSpace hp X := (accum hp).comp (vel hp)

theorem eval_state (x : PathSpace hp X) (ht : t ∈ p.w.times) :
    ev t (state hp x) = B (sol hp x t) := by
  apply (fullTime hp).match_values (f := path (state hp x)) (g := Bw (sol hp x))
    (d := path (vel hp x)) _ (fun _ hs => accum_d hp (vel hp x) hs) (fun _ hs => sol_d hp x hs) ht
  exact (accum_zero hp (vel hp x)).trans ((sol_data hp x).initial hp).2.1.symm

end Implicit
end ThinFilm
