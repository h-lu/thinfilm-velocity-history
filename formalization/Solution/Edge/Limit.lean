module

public import Solution.Edge.Iteration

/-! Limits for H²(h−H)/z³ and their increments. Uniqueness of limits
identifies the difference of coefficients without choosing B representatives. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {s t d z b : ℝ}

def cost (p : Setting) (hb : Zone b) := sourceCost p (firstCost p hb)
def heightCost (p : Setting) (hb : Zone b) := finalCost hb * cost p hb

theorem cost_pos (p : Setting) (hb : Zone b) : 0 < cost p hb := sourceCost_pos ..
theorem heightCost_pos (p : Setting) (hb : Zone b) : 0 < heightCost p hb :=
  mul_pos (finalCost_pos hb) (cost_pos ..)

def theta (hp : p.Valid) (b : ℝ) (y : Param hp) (t : ℝ) :=
  intercept b (W hp y t - W hp y 0)

theorem Step.scaled_diff (h : Step hp u y s t d) (hz : z ∈ Icc 0 R) :
    scaled (W hp y s-W hp y t) z = scaled (W hp y s) z - scaled (W hp y t) z := by
  rw [scaled_eq,scaled_eq,scaled_eq,h.r_sub hz,mul_sub]
  rfl

theorem linear_limit (h : Ready hp u y) (hb : Zone b) (ht : Still p u t) :
    Tendsto (scaled (W hp y t)) (𝓝[>] 0) (𝓝 (theta hp b y t)) := by
  have k := Step.initial h ht
  apply (k.six hb).limit.congr'
  filter_upwards [wet_eventually] with z hz
  rw [k.scaled_diff (Ioo_subset_Icc_self hz),scaled_eq (W hp y 0),
    show dz 1 (W hp y 0) z = 0 from r_zero hp y (Ioo_subset_Icc_self hz),mul_zero,sub_zero]

theorem theta_zero (h : Ready hp u y) (hb : Zone b) : theta hp b y 0 = 0 := by
  apply tendsto_nhds_unique (linear_limit h hb ⟨hp.initial,h.data.vanishes hp.start⟩)
  apply tendsto_const_nhds.congr'
  filter_upwards [wet_eventually] with z hz
  rw [scaled_eq,show dz 1 (W hp y 0) z = 0 from r_zero hp y (Ioo_subset_Icc_self hz),mul_zero]

theorem Step.theta_diff (h : Step hp u y s t d) (hb : Zone b) :
    intercept b (W hp y s - W hp y t) = theta hp b y s - theta hp b y t := by
  apply tendsto_nhds_unique (h.six hb).limit
  apply ((linear_limit h.ready hb h.left).sub (linear_limit h.ready hb h.right)).congr'
  filter_upwards [wet_eventually] with z hz using (h.scaled_diff (Ioo_subset_Icc_self hz)).symm

theorem Step.linear_rate (h : Step hp u y s t d) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖(scaled (W hp y s) z - theta hp b y s) - (scaled (W hp y t) z - theta hp b y t)‖ ≤
      modulus hb z * cost p hb * d := by
  rw [sub_sub_sub_comm,← h.scaled_diff ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,← h.theta_diff hb,
    mul_assoc]
  exact (h.six hb).rate hz

theorem Step.best (h : Step hp u y s t d) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    ‖r hp y s z-r hp y t z‖ ≤ heightCost p hb*z/K z^2*d := by
  have he := (h.six hb).final_height hz
  rw [h.r_sub ⟨hz.1.le,hz.2.le.trans hb.right.2⟩] at he
  exact he.trans_eq (by unfold heightCost cost; ring)

theorem Step.best_scale (h : Step hp u y s t d) (hb : Zone b) (hz : z ∈ Ioo 0 b) :
    Scale hp y s t d (heightCost p hb) z 2 := by
  have he {a : ℝ} (ha : Still p u a) : ‖r hp y a z‖ ≤ heightCost p hb*z/K z^2 := by
    have hl := (Step.initial h.ready ha).best hb hz
    rwa [r_zero hp y ⟨hz.1.le,hz.2.le.trans hb.right.2⟩,sub_zero,mul_one] at hl
  exact ⟨h.nn,he h.left,he h.right,h.best hb hz⟩

end ThinFilm.Edge
