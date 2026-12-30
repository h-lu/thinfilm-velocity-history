module

public import Solution.Trace.Comparison

/-! Source bounds in the observation interval. Exponents four and six
give the two steps of the edge argument. All constants multiply L, so
the same estimates apply to differences of data. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Modes
open Airy

structure Forcing (n : ℕ) (b L : ℝ) (y : Profile) : Prop where
  dom : InD y
  zone : Zone b
  nonneg : 0 ≤ L
  graph : ‖B y‖ ≤ L
  source_le : ∀ᵐ z ∂dx 0 b, ‖source y z‖ ≤ L / (z^2*K z^n)

variable {n : ℕ} {a b z L : ℝ} {y : Profile}

theorem term_norm (m : ℝ → ℝ) (z : ℝ) (y : Profile) :
    ‖term m y z‖ = |m z| * ‖source y z‖ := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem term_integrable {m : ℝ → ℝ} {A : Profile → Profile} (h : Zone b) (ha : a ∈ Ioo 0 b)
    (ht : HOne a R (A y) (term m y)) : Integrable (term m y) (dx a b) :=
  ((ht.mono le_rfl h.right.2 ha.2.le).mem).integrable (by norm_num)

theorem Forcing.term₁ (h : Forcing n b L y) :
    ∀ᵐ z ∂dx 0 b, ‖term μ₁ y z‖ ≤ 6 * L / K z ^ (n+1) := by
  filter_upwards [h.source_le, dx_ae 0 b] with z hF hz
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hs.pos
  rw [term_norm]
  refine (mul_le_mul hs.μ₁_bound hF (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ (K z) n]
  field_simp

theorem Forcing.term₂ (h : Forcing n b L y) :
    ∀ᵐ z ∂dx 0 b, ‖term ψ y z‖ ≤ 8 * L * K z^2 / (z * K z^n) := by
  filter_upwards [h.source_le, dx_ae 0 b] with z hF hz
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hs.pos
  rw [term_norm]
  refine (mul_le_mul hs.ψ_bound hF (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem Forcing.term₃ (h : Forcing n b L y) :
    ∀ᵐ z ∂dx 0 b, ‖term μ₃ y z‖ ≤ 4 * L / (z^2*K z ^ (n+1)) := by
  filter_upwards [h.source_le, dx_ae 0 b] with z hF hz
  have hs := h.zone.2 _ (Ioo_subset_Ioc_self hz)
  have hk := hs.kp
  have hx := hs.pos
  rw [term_norm]
  refine (mul_le_mul hs.μ₃_bound hF (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ (K z) n]
  field_simp

theorem Forcing.first (h : Forcing n b L y) (hz : z ∈ Ioc 0 b) :
    ‖A₁ y z‖ ≤ 6 * L * z / K z^(n+1) := by
  have ht := h.zone.mono hz
  have hk := ht.size.kp
  have hL := h.nonneg
  have hl := ((A₁_zero h.dom).const_sub (A₁ y z)).norm
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hz.1] with a ha
  rw [← variation₁ h.dom ha.1 ht.right.2 ha.2]
  have ha' : a ∈ Ioo 0 R := ⟨ha.1,ha.2.trans_le ht.right.2⟩
  have hi := term_integrable ht ha (link₁ h.dom ha')
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : ∀ᵐ x ∂dx a z, ‖term μ₁ y x‖ ≤ 6 * L / K z^(n+1) := by
    filter_upwards [dx_ae a z, h.term₁.filter_mono (ae_mono (dx_le ha.1.le hz.2))] with x hx hx'
    have he := K_anti (ha.1.trans hx.1) ht.size.unit.2 hx.2.le
    exact hx'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hk.le he _))
  have he := integral_mono_ae hi.norm (integrable_const _) hm
  rw [integral_const, dx_real ha.2.le, smul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (sub_le_self _ ha.1.le)
    (by positivity : 0 ≤ 6 * L / K z^(n+1))).trans_eq (by ring))

theorem barrier_deriv (h : Size z) (hL : 0 ≤ L) (hn : n ≤ 7) :
    ∃ d, HasDerivAt (fun x => -(8 * L) / (x * K x ^ n)) d z ∧
      4 * L / (z^2 * K z^n) ≤ d := by
  have hz := h.pos
  have hk := h.kp
  have h₁ := (hasDerivAt_id' z).mul (K_pow_deriv n h.unit)
  have hd := (hasDerivAt_const z (-(8*L))).div h₁ (show z * K z ^ n ≠ 0 by positivity)
  refine ⟨8*L * (K z ^ 3 - n) / (z^2 * K z^n * K z^3), hd.congr_deriv ?_, ?_⟩
  · simp only [zero_mul, one_mul, Pi.mul_apply]
    field_simp
    ring
  field_simp
  have h₇ : (n:ℝ) ≤ 7 := by exact_mod_cast hn
  have hn' : K z ^ 3 ≤ 2 * (K z ^ 3 - n) := by linarith [h.k3]
  linarith [mul_le_mul_of_nonneg_left hn' hL]

end ThinFilm.Modes
