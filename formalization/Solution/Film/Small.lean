module

public import Solution.Film.Excess

/-! One open neighborhood suffices for solvability, uniqueness,
nonvanishing and uniform bounds in the subsequent trace calculation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Curve Airy

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {z t : ℝ}

abbrev Ht (hp : p.Valid) (u : Profile) (y : Param hp) := height p u (W hp y)

structure Ready (hp : p.Valid) (u : Profile) (y : Param hp) extends Fits hp u y where
  close : ∀ t ∈ p.w.times, ∀ z ∈ Ioc 0 R, ‖Ht hp u y t z / (H z : ℂ) - 1‖ ≤ 1 / 2
  proper : eNorm p (W hp y) < Uniqueness.bound hp
  unique : ‖base hp y‖ < Uniqueness.radius hp (Uniqueness.whole hp)
  bounded : ‖input hp y‖ ≤ 1
  velocity : ‖tangent hp y‖ ≤ 1

theorem small_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : U p → E}
    (h : Tendsto g (𝓝 0) (𝓝 0)) (L : E →L[ℂ] F) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : U p), ‖L (g x)‖ < r := by
  have he := (L.continuous.tendsto 0).comp h
  rw [map_zero] at he
  exact he.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))

theorem ready_near (hp : p.Valid) :
    ∀ᶠ x in 𝓝 (0 : U p), Ready hp (history x) (param hp x) := by
  obtain ⟨C,hC,h⟩ := Lift.mult_bound hp
  have lim := param_limit hp
  filter_upwards [fits_near hp,
    small_map lim (coord hp) (half_pos (Uniqueness.bound_pos hp)),
    small_map lim (base hp) (Uniqueness.radius_pos hp (Uniqueness.whole hp)),
    small_map lim (input hp) zero_lt_one,small_map lim (tangent hp) zero_lt_one,
    small_map lim (input hp) (div_pos (half_pos zero_lt_one) hC)] with x hx hw ha hi hv hs
  refine ⟨hx,?_,?_,ha,hi.le,hv.le⟩
  · intro t ht z hz
    rw [Ht,hx.ht_eq ht, show (H z : ℂ) = Modes.wave z from rfl,Lift.ratio_eq hp _ ((W_mem hp _).1.dom ht) hz,
      ← eval_input hp _ ht]
    exact (h _ _ hz).trans ((le_div_iff₀' hC).mp
      ((Curve.sup _ ht).trans hs.le))
  rw [coord_eq] at hw
  exact (eNorm_le_jet ..).trans_lt (by linarith)

namespace Ready
variable (h : Ready hp u y)
include h

theorem lower (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) :
    H z / 2 ≤ ‖Ht hp u y t z‖ := by
  have hh := positive hz
  have hb := h.close t ht z hz
  have he := norm_sub_norm_le (1:ℂ) (Ht hp u y t z / H z)
  rw [norm_sub_rev] at he
  have hl := he.trans hb
  rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at hl
  rw [div_eq_inv_mul]
  exact (le_div_iff₀ hh).mp (by linarith)

theorem nonzero (ht : t ∈ p.w.times) (hz : z ∈ Ioc 0 R) : Ht hp u y t z ≠ 0 :=
  norm_pos_iff.mp ((half_pos (positive hz)).trans_le (h.lower ht hz))

theorem uniqueness (Z : Field) (hz : Solves p u Z) (hb : eNorm p Z < Uniqueness.bound hp) :
    ∀ t ∈ p.w.times, EqOn (Z t) (W hp y t) (Icc 0 R) :=
  Uniqueness.unique hp hz h.toFits.solves _ (fun _ ht => h.toFits.root ht)
    h.unique hb h.proper

end Ready
end ThinFilm.Implicit
