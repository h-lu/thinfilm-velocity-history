module

public import Solution.Curve.Integral

/-! The bounded inverse from Lemma 3.2 as a linear map into the audited
intersection coordinates. An arbitrary Hölder path parametrizes G₀ by
subtracting its initial value and integrating. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {p : Setting}

theorem jet_le_eNorm (p : Setting) (W : Field) : ‖eJet p W‖ ≤ eNorm p W := by
  rw [eNorm,Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem eNorm_le_jet (p : Setting) (W : Field) : eNorm p W ≤ 2 * ‖eJet p W‖ := by
  rw [eNorm,two_mul]
  exact add_le_add (norm_fst_le _) (norm_snd_le _)

namespace Implicit
open Curve Parabolic

variable (hp : p.Valid) {t : ℝ}

def force (x : PathSpace hp X) := path (accum hp (anchor (fullTime hp) x))
def sol (x : PathSpace hp X) := build p (force hp x)

theorem force_d (x : PathSpace hp X) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (force hp x) (ev t x - ev 0 x) p.w.times t := by
  have h := accum_d hp (anchor (fullTime hp) x) ht
  rw [eval_anchor _ ht] at h
  exact h

theorem force_data (x : PathSpace hp X) : InG₀ p (force hp x) ∧
    ‖jet 1 p.α p.w.times (force hp x)‖ ≤
      (1+p.w.τ)*‖anchor (F := X) (fullTime hp)‖*‖x‖ := by
  let y := anchor (fullTime hp) x
  have he : EqOn (primitive 0 (path y)) (force hp x) p.w.times :=
    fun _ ht => (eval_accum hp y ht).symm
  have h := integrated hp y
  refine ⟨⟨h.1.congr he,accum_zero hp y,?_⟩,?_⟩
  · rw [(force_d hp x hp.initial).derivWithin (hp.ud _ hp.initial),sub_self]
  rw [← HolderPath.jet_eq he, mul_assoc]
  exact h.2.trans (mul_le_mul_of_nonneg_left ((anchor _).le_opNorm x)
    (add_nonneg zero_le_one hp.1.tau.le))

theorem sol_data (x : PathSpace hp X) : InE₀ p (sol hp x) :=
  (compatible hp (force_data hp x).1).1

theorem sol_law (x : PathSpace hp X) : EqOn (parabolic p (sol hp x)) (force hp x) p.w.times :=
  law hp (force_data hp x).1

def solCost := totalCost p * ((1+p.w.τ) * ‖anchor (F := X) (fullTime hp)‖)

theorem sol_bound (x : PathSpace hp X) :
    eNorm p (sol hp x) ≤ solCost hp * ‖x‖ := by
  rw [solCost, mul_assoc (totalCost p)]
  exact (compatible hp (force_data hp x).1).2.trans
    (mul_le_mul_of_nonneg_left (force_data hp x).2 (zero_le_one.trans (total_ge hp)))

theorem sol_linear (a : ℂ) (x y : PathSpace hp X) :
    eJet p (sol hp (a • x + y)) = a • eJet p (sol hp x) + eJet p (sol hp y) := by
  have hx := sol_data hp x
  have hy := sol_data hp y
  have hz := sol_data hp (a • x + y)
  rw [← (hx.1.combine hy.1 hp a).2,hz.1.eq_iff (hx.combine hy hp a).1]
  apply hz.unique (hx.combine hy hp a) hp (sol_law hp _)
  intro t ht
  rw [hx.1.parabolic_comb hy.1 hp a ht,Pi.add_apply,Pi.smul_apply, sol_law hp x ht,
    sol_law hp y ht]
  simp only [force,path,map_add,map_smul]

theorem sol_add (x y : PathSpace hp X) :
    eJet p (sol hp (x+y)) = eJet p (sol hp x) + eJet p (sol hp y) := by
  simpa only [one_smul] using sol_linear hp 1 x y

@[simp] theorem sol_zero : eJet p (sol hp 0) = 0 := by
  have h := sol_add hp 0 0
  rw [zero_add] at h
  exact (add_left_cancel (by rw [add_zero]; exact h :
    eJet p (sol hp 0) + 0 = eJet p (sol hp 0) + eJet p (sol hp 0))).symm

def solution : PathSpace hp X →L[ℂ] EJets :=
  LinearMap.mkContinuous
    { toFun := fun x => eJet p (sol hp x)
      map_add' := sol_add hp
      map_smul' := fun a x => by
        simpa only [add_zero,sol_zero,RingHom.id_apply] using sol_linear hp a x 0 }
    (solCost hp) (fun x => (jet_le_eNorm ..).trans (sol_bound hp x))

theorem solution_eq (x : PathSpace hp X) : solution hp x = eJet p (sol hp x) := rfl

end Implicit
end ThinFilm
