module

public import Solution.Sector.Recovery
public import Solution.External.DenseLimit

/-! Real time, including strong continuity at zero via the elliptic range. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Sector
open OAI.RegularPointCoordinates
variable {t s : ℝ}

def S (t : ℝ) : Op := if 0 < t then E t else 1
def D (t : ℝ) : Op := -deriv E t

@[simp] theorem S_zero : S 0 = 1 := by simp [S]
theorem S_eq (ht : 0 < t) : S t = E t := ite_eq_left ht
theorem S_norm (t : ℝ) : ‖S t‖ ≤ 1 := by
  unfold S
  split_ifs with ht
  · exact contract (real_mem ht)
  exact op_norm_one

theorem S_add (ht : 0 ≤ t) (hs : 0 ≤ s) : S (t+s) = S t * S s := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [zero_add,S_zero,one_mul]
  rcases hs.eq_or_lt with rfl|hs
  · rw [add_zero,S_zero,mul_one]
  have h := real_mem (add_pos ht hs)
  rw [Complex.ofReal_add] at h
  rw [S_eq (add_pos ht hs),S_eq ht,S_eq hs,Complex.ofReal_add]
  exact addition (real_mem ht) (real_mem hs) h

theorem S_comm (t : ℝ) : Commute inverseX (S t) := by
  unfold S
  split_ifs with ht
  · exact commute (real_mem ht)
  exact Commute.one_right _

theorem DS (ht : 0 < t) : D t * inverseX = S t := by
  rw [D,neg_mul _ inverseX,(evolution (real_mem ht)).1,neg_neg,S_eq ht]

theorem SD (ht : 0 < t) : inverseX * D t = S t := by
  rw [D,mul_neg inverseX,(evolution (real_mem ht)).2,neg_neg,S_eq ht]

theorem inverse_dense : DenseRange inverseX := by
  change Dense (LinearMap.range inverseX.toLinearMap : Set X)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have he := inverse_coercive x
  rw [hx (inverseX x) ⟨x,rfl⟩,Complex.zero_re] at he
  apply weakInverse_injective
  rw [map_zero]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (weakInverse x)])

theorem diff_estimate {z : ℂ} (hz : z ∈ Ω) (x : X) :
    ‖E z (inverseX x) - inverseX x‖ ≤ ‖z‖ * ‖x‖ := by
  have hu : Tendsto (fun n => approx n z (inverseX x)) atTop (𝓝 (E z (inverseX x))) :=
    ((ContinuousLinearMap.apply ℂ X (inverseX x)).continuous.tendsto _).comp (approx_lim hz)
  apply le_of_tendsto (hu.sub_const _).norm
  filter_upwards with n
  have h0 : LowerReal 0 (0 : Op) := by intro y; simp
  have he := exp_difference (accretive hz n) h0 (Commute.zero_right _) (inverseX x)
  simp only [neg_zero,NormedSpace.exp_zero,one_apply_eq_self,sub_zero,smul_apply,norm_smul] at he
  rw [approx,smul_neg]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← op_eval,← (inv_comm _).eq]
  exact ((Rn n).le_of_opNorm_le (Rn_contract n) x).trans_eq (one_mul _)

theorem core_time (t : ℝ) (x : X) :
    ‖S t (inverseX x) - inverseX x‖ ≤ |t| * ‖x‖ := by
  unfold S
  split_ifs with ht
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using diff_estimate (real_mem ht) x
  simp only [one_apply_eq_self,sub_self,norm_zero]
  positivity

theorem strong_zero (x : X) : Tendsto (fun t => S t x) (𝓝 0) (𝓝 x) := by
  let Q := fun t => (S t).restrictScalars ℝ
  have hQ (t : ℝ) : ‖Q t‖ ≤ 1 :=
    (ContinuousLinearMap.norm_restrictScalars _).trans_le (S_norm _)
  apply tendsto_contraction_of_denseRange inverse_dense hQ (B := ContinuousLinearMap.id ℝ X)
    ContinuousLinearMap.norm_id_le _ x
  intro y
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.mul_const ‖y‖
  rw [abs_zero,zero_mul] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun t => by rw [dist_eq_norm]; exact core_time t y) ht

end ThinFilm.Sector
