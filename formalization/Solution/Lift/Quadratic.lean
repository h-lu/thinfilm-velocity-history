module

public import Solution.Lift.Multiplier

/-! The borderline quadratic remainder belongs to X. This uses the
integrability of 1/(z K⁴) from the trace estimates and the graph bound. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Lift
open Modes Airy

def factor (z : ℝ) : ℂ := (z : ℂ)^2 / wave z

theorem wave_ne {z : ℝ} (hz : z ∈ Ioc 0 R) : wave z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (positive hz).ne'

theorem factor_mem : MemLp factor 2 weight := by
  have hs : ContinuousOn factor (Ioc 0 R) :=
    (Complex.continuous_ofReal.continuousOn.pow 2).div
      (wave_cts.mono Ioc_subset_Icc_self) fun _ hz => wave_ne hz
  have hi : ContinuousOn (fun z => ‖factor z‖ ^ 2 / H z ^ 3) (Ioc 0 R) :=
    (hs.norm.pow 2).div ((wave_continuous.mono Ioc_subset_Icc_self).pow 3)
      (fun _ hx => pow_ne_zero _ (positive hx).ne')
  apply (weight_mem ((hs.mono Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
  obtain ⟨b,h⟩ := eventually_zone.exists
  apply dx_glue (Ioc_subset_Icc_self h.right) _
    ((memLp_cts (hi.mono (Icc_subset_Ioc h.1 le_rfl))).integrable (by norm_num))
  apply ((dx_invK4 h).1.const_mul 32).mono'
    ((hi.mono ((Ioo_subset_Ioo le_rfl h.right.2).trans Ioo_subset_Ioc_self)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [dx_ae 0 b] with z hz
  have ht := h.2 z (Ioo_subset_Ioc_self hz)
  have hh := ht.hp
  have hk := ht.kp
  have hp := hz.1
  rw [Real.norm_of_nonneg (by positivity), factor, norm_div, norm_pow, wave, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hh]
  calc
    _ = z^4 / H z^5 := by field_simp
    _ ≤ z^4 / (z*K z/2)^5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith [ht.low]) 5)
    _ = 32 * (1 / (z*K z^5)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      · exact ht.k1
      · decide

abbrev Data := ℂ × X

def numerator (p : Setting) (y : Data) (z : ℝ) : ℂ :=
  y.1 * delta p z + dz 1 (solve y.2) z

def amp (p : Setting) (y : Data) (z : ℝ) : ℂ := numerator p y z / (z:ℂ)

def ratio (p : Setting) (y : Data) (z : ℝ) : ℂ := numerator p y z / wave z

variable {p : Setting} {z : ℝ}

theorem numerator_bound (hp : p.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Data) z, z ∈ Ioc 0 R → ‖numerator p y z‖ ≤ C * ‖y‖ * z := by
  obtain ⟨D,hD,h⟩ := delta_bound hp
  refine ⟨D + graphConstant, add_pos hD graphConstant_pos,fun y z hz => ?_⟩
  have h₁ := (solve_in y.2).graph_est hz
  rw [solve_B] at h₁
  unfold numerator
  apply (norm_add_le ..).trans
  rw [norm_mul,add_mul,add_mul, mul_comm D ‖y‖, mul_assoc ‖y‖]
  refine add_le_add ?_ (h₁.trans ?_)
  · exact mul_le_mul (norm_fst_le y) (h _ hz) (norm_nonneg _) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_snd_le y) graphConstant_pos.le) hz.1.le

theorem numerator_eq (p : Setting) (y : Data) (hz : z ∈ Ioc 0 R) :
    numerator p y z = y.1 * delta p z + inverseJet 1 (by decide) z hz y.2 := rfl

theorem quot_multiplier (hp : p.Valid) {g : Profile} (hg : ContinuousOn g (Ioc 0 R))
    (hn : ∀ z ∈ Ioc 0 R, g z ≠ 0)
    {M : ℝ} (hm : 0 < M) (hb : ∀ z ∈ Ioc 0 R, z / ‖g z‖ ≤ M) :
    Multiplier (fun y z => numerator p y z / g z) := by
  obtain ⟨C,hC,h⟩ := numerator_bound hp
  refine ⟨?_,?_,?_,C*M,mul_pos hC hm,?_⟩
  · intro y
    exact ((continuousOn_const.mul ((delta_cts hp).mono Ioc_subset_Icc_self)).add
      ((solve_in y.2).1.slope_cts.mono Ioc_subset_Icc_self)).div hg hn
  · intro y x z hz
    simp only [numerator_eq p _ hz, Prod.fst_add,Prod.snd_add,map_add]
    ring
  · intro a y z hz
    simp only [numerator_eq p _ hz, Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
    ring
  · intro y z hz
    rw [norm_div]
    apply (div_le_div_of_nonneg_right (h y _ hz) (norm_nonneg _)).trans
    rw [mul_div_assoc, mul_right_comm C M]
    exact mul_le_mul_of_nonneg_left (hb _ hz) (by positivity)

theorem amp_mul (hp : p.Valid) : Multiplier (amp p) :=
  quot_multiplier hp Complex.continuous_ofReal.continuousOn
    (fun _ hz => Complex.ofReal_ne_zero.mpr hz.1.ne') zero_lt_one (by
      intro z hz
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1,div_self hz.1.ne'])

theorem ratio_mul (hp : p.Valid) : Multiplier (ratio p) := by
  obtain ⟨M,hM,h⟩ := wave_ratio_bound
  apply quot_multiplier hp (wave_cts.mono Ioc_subset_Icc_self) (fun _ hz => wave_ne hz) hM
  intro z hz
  rw [wave, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive hz)]
  exact h _ (Ioc_subset_Icc_self hz)

end ThinFilm.Lift
