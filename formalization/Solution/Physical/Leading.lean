module

public import Solution.Physical.Dissipation

/-! Uniform real leading law. The fixed positive lower bound for the cube
root of the speed is valid for all times of each prescribed history. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit.Physical
open Airy Modes

theorem leading_est {z H h C l c : ℝ} (hz : z ∈ Ioo 0 1) (hH : 0 < H)
    (hC : 0 < C) (hc : 0 < c) (hl : c ≤ l) (hh : |h/H - l| ≤ C * (z/H)) :
    |h/(z*(K z * l))-1| ≤ |H/(z*K z)-1| + (C/c)*(K z)⁻¹ := by
  have kp := K_pos hz
  have hp := hz.1
  have lp := hc.trans_le hl
  rw [show h/(z*(K z * l))-1 = H/(z*K z)-1 + (h/H-l)*(H/(z*K z*l)) by field_simp; ring]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  rw [abs_mul,abs_of_pos (show 0 < H/(z*K z*l) by positivity)]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  rw [show C*(z/H)*(H/(z*K z*l)) = (C/l)*(K z)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le hc hl) (by positivity)

variable {p : Setting} {hp : p.Valid} {u : ℝ → ℝ} {y : Param hp} {t : ℝ}
  (h : Physical hp u y)
include h

theorem leading :
    TendstoUniformlyOn (fun z t => Hreal hp u y t z /
      (z * (3 * (1 + u t) * Real.log (1 / z)) ^ (1 / 3 : ℝ)))
      (fun _ => 1) (𝓝[>] 0) p.w.times := by
  let c := (1 - ‖control p (complexify u)‖)^(1/3:ℝ)
  have hs := sub_pos.mpr h.under
  have hc : 0 < c := Real.rpow_pos_of_pos hs _
  have he := ((height_equiv.sub_const 1).abs).add
    ((tendsto_inv_atTop_zero.comp K_top).const_mul (graphConstant/c))
  rw [sub_self,abs_zero,mul_zero,add_zero] at he
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_zone,Lift.delta_zero hp,he.eventually_lt_const hε] with z hz hd hm
  intro t ht
  have hv := h.speed ht
  have hl : c ≤ (1+u t)^(1/3:ℝ) := by
    have hu := h.data.sup ht
    rw [complexify,Complex.norm_real,Real.norm_eq_abs] at hu
    exact Real.rpow_le_rpow hs.le (by linarith [(abs_le.mp hu).1]) (by norm_num)
  have hh := h.toReady.contact_rate ht hz.right hd
  rw [real_root hv,h.ht_cast ht (Ioc_subset_Icc_self hz.right),← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have h₁ := hz.2 z (right_mem_Ioc.mpr hz.1)
  rw [dist_comm,Real.dist_eq,show 3*(1+u t)*Real.log (1/z) =
      3*Real.log (1/z)*(1+u t) by ring,
    Real.mul_rpow (log_pos h₁.unit).le hv.le]
  exact (leading_est h₁.unit h₁.hp graphConstant_pos hc hl hh).trans_lt hm

end ThinFilm.Implicit.Physical
