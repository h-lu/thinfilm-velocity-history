module

public import Solution.Implicit.Velocity

/-! The history enters through u''/3. The support assumption gives
zero data both initially and on the entire observation interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Curve

variable {p : Setting} {t : ℝ} {u : Profile}

theorem Input.flat (hu : Input p u) (ht : t ∉ Icc p.w.a p.w.b) (j : ℕ) :
    iteratedDerivWithin j u p.w.times t = 0 := by
  have h : u =ᶠ[𝓝 t] (fun _ => 0) :=
    (isClosed_Icc.isOpen_compl.eventually_mem ht).mono fun _ hz => hu.vanishes hz
  rw [(h.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq h.eq_of_nhds]
  simp

theorem Setting.Valid.start (hp : p.Valid) : (0:ℝ) ∉ Icc p.w.a p.w.b :=
  fun h => hp.1.2.1.not_ge h.1

theorem Setting.Valid.after (hp : p.Valid) (ht : t ∈ p.w.observe) :
    t ∉ Icc p.w.a p.w.b := fun h => hp.1.2.2.2.1.not_ge (ht.1.trans h.2)

theorem Input.tail (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) : u t = 0 :=
  hu.vanishes (hp.after ht)

theorem Input.tail_deriv (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.observe) :
    derivWithin u p.w.times t = 0 := by
  simpa only [iteratedDerivWithin_one] using hu.flat (hp.after ht) 1

theorem Input.initial_deriv (hu : Input p u) (hp : p.Valid) :
    derivWithin u p.w.times 0 = 0 := by
  simpa only [iteratedDerivWithin_one] using hu.flat hp.start 1

theorem Input.sup (hu : Input p u) (ht : t ∈ p.w.times) : ‖u t‖ ≤ ‖control p u‖ := by
  rw [hu.norm]
  exact hu.1.sup ht

theorem Input.accel (hu : Input p u) (hp : p.Valid) (ht : t ∈ p.w.times) :
    HasDerivWithinAt (derivWithin u p.w.times) (iteratedDerivWithin 2 u p.w.times t)
      p.w.times t := by
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
  exact (hu.1.step hp.ud).1.has le_rfl ht

theorem Input.accel_holder (hu : Input p u) (hp : p.Valid) :
    HolderPath 0 p.α p.w.times (iteratedDerivWithin 2 u p.w.times) ∧
      ‖jet 0 p.α p.w.times (iteratedDerivWithin 2 u p.w.times)‖ ≤ ‖control p u‖ := by
  have h := hu.1.step hp.ud
  have h' := h.1.step hp.ud
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,hu.norm]
  exact ⟨h'.1,h'.2.trans h.2⟩

namespace Implicit
variable (hp : p.Valid)

include hp in
theorem history_slot (x : U p) (ht : t ∈ p.w.times) :
    slotL 2 ℂ 2 t x.val = iteratedDerivWithin 2 (history x) p.w.times t := by
  obtain ⟨hu,hx⟩ := history_data hp x
  have h := hu.1.slot_eq le_rfl ht
  rw [← hu.val,hx] at h
  exact h

def accel : U p →L[ℂ] PathSpace hp ℂ :=
  Curve.linear (fullTime hp) (fun x => iteratedDerivWithin 2 (history x) p.w.times) 1
    (fun x => by
      obtain ⟨hu,hx⟩ := history_data hp x
      have h := hu.accel_holder hp
      rw [hx] at h
      rw [one_mul]
      exact h)
    (fun x y t ht => by simp only [← history_slot hp _ ht,Submodule.coe_add,map_add])
    (fun a x t ht => by simp only [← history_slot hp _ ht,Submodule.coe_smul_of_tower,map_smul])

theorem eval_accel (hu : Input p u) (ht : t ∈ p.w.times) :
    ev t (accel hp (control p u)) = iteratedDerivWithin 2 u p.w.times t := by
  rw [accel, eval_linear _ _ _ _ _ _ _ ht,hu.history_control hp]

abbrev Param := PathSpace hp ℂ × PathSpace hp X

def drive : U p →L[ℂ] Param hp := (((3:ℂ)⁻¹) • accel hp).prod 0

theorem drive_fst (hu : Input p u) (ht : t ∈ p.w.times) :
    ev t (drive hp (control p u)).1 = iteratedDerivWithin 2 u p.w.times t / 3 := by
  change ev t ((3:ℂ)⁻¹ • accel hp (control p u)) = _
  rw [map_smul,eval_accel hp hu ht,smul_eq_mul,div_eq_inv_mul]

@[simp] theorem drive_snd (x : U p) : (drive hp x).2 = 0 := rfl

end Implicit
end ThinFilm
