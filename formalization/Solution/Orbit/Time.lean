module

public import Solution.Orbit.Path

/-! The half-step smoothing estimate and an integrable bound on the
V-valued derivative of B⁻¹J(t). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Sector Modes Airy
variable {t : ℝ}

theorem K_half (h : Size t) : K (t/2) ≤ 2 * K t := by
  have hs : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos h.pos,(half_lt_self h.pos).trans h.unit.2⟩
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  simp only [mul_pow]
  rw [K_cube hs,show 1/(t/2) = 2*(1/t) from by ring,
    Real.log_mul (by norm_num) (one_div_ne_zero h.pos.ne')]
  linarith [K_cube h.unit,h.k3,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem slice_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), √t * ‖second (J t)‖ ≤ C*K t := by
  obtain ⟨C,hC,hc⟩ := path_norm
  obtain ⟨b,hb,h⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hc
  have hc' := Sector.cost_pos
  refine ⟨√2*√Sector.cost*C*2,by positivity,?_⟩
  filter_upwards [eventually_size,Ioo_mem_nhdsGT hb] with t ht he
  have hh := half_pos ht.pos
  have hl : inV (J t) = lifted (t/2) (path (t/2)) := propagates.inV_eq ht.pos
  have hv := lift_norm hh (path (t/2))
  have hp : ‖path (t/2)‖ ≤ C * (2*K t) :=
    (h (show t/2 ∈ Ioo 0 b from ⟨hh,(half_lt_self ht.pos).trans he.2⟩)).trans
      (mul_le_mul_of_nonneg_left (K_half ht) hC.le)
  rw [← (double ht.pos).1.1.norm,hl]
  have hr : √t = √2 * √(t/2) := by
    rw [← Real.sqrt_mul (by norm_num),mul_div_cancel₀ t (two_ne_zero' ℝ)]
  rw [hr,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans_eq (by ring)

def smoothSeed (t : ℝ) := weakInverse (path t)
theorem seed_has (ht : 0 < t) :
    HasDerivAt smoothSeed (-(inV (J t))) t := by
  rw [show inV (J t) = _ from propagates.inV_eq ht,← map_neg]
  exact clm_d weakInverse (propagates.has ht)

theorem seed_pivot (ht : 0 < t) : embedding (smoothSeed t) = S t seed :=
  lift_eq ht _

def modulus (C t : ℝ) := 4*C*(√t*K t)
def slope (C t : ℝ) := 4*C*(1/(2*√t) * K t + √t * (-1/(t*K t^2)))

theorem modulus_d (h : Size t) (C : ℝ) : HasDerivAt (modulus C) (slope C t) t :=
  (((Real.hasDerivAt_sqrt h.pos.ne').mul (K_deriv h.unit)).const_mul _)

theorem modulus_lim (C : ℝ) : Tendsto (modulus C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  unfold modulus
  simpa only [pow_one,mul_zero] using (small_sqrt_log 1).const_mul (4*C)

theorem slope_ge (h : Size t) {C : ℝ} (hc : 0 ≤ C) :
    C*K t / √t ≤ slope C t := by
  have ht := h.pos
  have hk := h.kp
  have hs := Real.sqrt_pos.mpr ht
  unfold slope
  field_simp
  rw [Real.sq_sqrt ht.le]
  nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ K t^3 by linarith [h.k3]) (mul_nonneg hc ht.le)]

end ThinFilm.Orbit
