module

public import Solution.Airy.Wave
public import Solution.External.Riccati

/-!
Only a logarithmic slope estimate is needed. The independent variable tends
to +∞. All comparisons of derivatives are made beyond a finite threshold.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Real

namespace ThinFilm.Airy

private theorem eventually_lower {f g df dg : ℝ → ℝ} {b a : ℝ} (hb : b < a)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (df t) t ∧ HasDerivAt g (dg t) t ∧
      a * dg t ≤ df t) (hg : Tendsto g atTop atTop) :
    ∀ᶠ t in atTop, b < f t / g t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hd
  let u := fun t => f t - a * g t
  have hd' (t : ℝ) (ht : T ≤ t) : HasDerivAt u (df t - a * dg t) t :=
    (hT t ht).1.sub ((hT t ht).2.1.const_mul a)
  have hm : MonotoneOn u (Ici T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hT t (interior_subset ht)).2.2)
  filter_upwards [eventually_ge_atTop T, hg.eventually (eventually_gt_atTop 0),
    (hg.const_div_atTop (u T)).eventually_const_lt (sub_neg.mpr hb)] with t ht hp hu
  have h := hm le_rfl ht ht
  rw [lt_div_iff₀ hp] at hu ⊢
  dsimp only [u] at h hu
  linarith

/-- A ratio limit for a growing denominator. -/
theorem ratio_top {f g df dg : ℝ → ℝ} {l : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (df t) t ∧ HasDerivAt g (dg t) t ∧ 0 < dg t)
    (hg : Tendsto g atTop atTop) (hr : Tendsto (fun x => df x / dg x) atTop (𝓝 l)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 l) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    refine eventually_lower (df := df) (dg := dg) ha ?_ hg
    filter_upwards [hd, hr.eventually_const_lt ha'] with t ht h
    exact ⟨ht.1, ht.2.1, ((lt_div_iff₀ ht.2.2).mp h).le⟩
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have h := eventually_lower (f := fun t => -f t) (df := fun t => -df t) (dg := dg)
      (neg_lt_neg ha') (by
        filter_upwards [hd, hr.eventually_lt_const ha] with t ht he
        refine ⟨ht.1.neg, ht.2.1, ?_⟩
        rw [neg_mul, neg_le_neg_iff]
        exact ((div_lt_iff₀ ht.2.2).mp he).le) hg
    simpa only [neg_div, neg_lt_neg_iff] using h

def normalized (t : ℝ) := deriv Bi t / (√t * Bi t)

theorem normalized_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt normalized (√t * (1 - normalized t ^ 2) - normalized t / (2*t)) t := by
  have hb := bi_pos ht.le
  have hs := Real.sqrt_pos.mpr ht
  refine ((bi_second t).div ((Real.hasDerivAt_sqrt ht.ne').mul (bi_deriv t))
    (mul_pos hs hb).ne').congr_deriv ?_
  simp only [normalized, Pi.mul_apply]
  field_simp
  nlinarith [Real.sq_sqrt ht.le, congrArg (fun v => v * (Bi t)^2 * t)
    (Real.sq_sqrt ht.le), congrArg (fun v => v * deriv Bi t * Bi t) (Real.sq_sqrt ht.le)]

theorem normalized_limit : Tendsto normalized atTop (𝓝 1) := by
  apply OAI.DefocusingNLS.spectralRiccati_tendsto_one normalized
    (fun t => √t * (1-normalized t^2) - normalized t / (2*t)) (fun _ => 0) 1 0 le_rfl
  · exact fun _ ht => (normalized_deriv (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt
  · exact fun _ ht => normalized_deriv (zero_lt_one.trans_le ht)
  · intro t ht
    have h := zero_lt_one.trans_le ht
    exact (div_pos (bi_deriv_pos h.le) (mul_pos (Real.sqrt_pos.mpr h) (bi_pos h.le))).le
  · exact fun _ _ => le_rfl
  · simp
  · simp

def modelZ (t : ℝ) := 1 / (2 * √t * Bi t ^ 2)
def correction (t : ℝ) := 1 / (4 * (√t) ^ 3)

theorem correction_zero : Tendsto correction atTop (𝓝 0) :=
  (((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
    Real.tendsto_sqrt_atTop).const_mul_atTop (by norm_num : (0:ℝ) < 4)).const_div_atTop 1

theorem modelZ_zero : Tendsto modelZ atTop (𝓝 0) :=
  ((Real.tendsto_sqrt_atTop.const_mul_atTop two_pos).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp bi_top)).const_div_atTop 1

theorem modelZ_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt modelZ ((normalized t + correction t) * (-1 / Bi t ^ 2)) t := by
  have hb := bi_pos ht.le
  have hs := Real.sqrt_pos.mpr ht
  refine ((hasDerivAt_const t (1:ℝ)).div (((Real.hasDerivAt_sqrt ht.ne').const_mul 2).mul
    ((bi_deriv t).pow 2)) (show 2 * √t * Bi t ^ 2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, normalized, correction, Nat.cast_ofNat]
  field_simp
  ring

theorem modelZ_ratio : Tendsto (fun t => modelZ t / airyZ t) atTop (𝓝 1) := by
  have df : ∀ᶠ t in atTop, HasDerivAt modelZ ((normalized t + correction t) *
      (-1 / Bi t ^ 2)) t := (eventually_gt_atTop 0).mono fun _ h => modelZ_deriv h
  have dg : ∀ᶠ t in atTop, HasDerivAt airyZ (-1 / Bi t ^ 2) t :=
    (eventually_gt_atTop 0).mono fun _ h => coord_deriv h.le
  have hn : ∀ᶠ t in atTop, -1 / Bi t ^ 2 ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => div_ne_zero (by norm_num)
      (pow_ne_zero _ (bi_pos h.le).ne')
  apply HasDerivAt.lhopital_zero_atTop df dg hn modelZ_zero coord_zero
  simpa only [add_zero] using (normalized_limit.add correction_zero).congr'
    (hn.mono fun t ht => (mul_div_cancel_right₀ _ ht).symm)

end ThinFilm.Airy
