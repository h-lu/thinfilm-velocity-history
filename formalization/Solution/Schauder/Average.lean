module

public import Solution.Schauder.Bound

/-! The small triangle in the mild formula. Only strong continuity of the
semigroup is required on the diagonal. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Schauder
open Sector
variable {α T s t : ℝ} {f : ℝ → X}

theorem average_est {C : ℝ} (hf : HolderPath 0 α (Icc 0 T) f)
    (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) (h : s < t)
    (hb : ∀ r ∈ Ioo 0 (t-s), ‖kernel f t r - f s‖ ≤ C) :
    ‖(t-s)⁻¹ • term f t (t-s) - f s‖ ≤ C := by
  have hh := sub_pos.mpr h
  have hi := kernel_int hf ht (show t-s ∈ Icc 0 t from ⟨hh.le,sub_le_self _ hs⟩)
  have he : (∫ r, kernel f t r - f s ∂dx 0 (t-s)) = term f t (t-s) - (t-s) • f s := by
    rw [integral_sub hi (integrable_const _),integral_const,dx_real hh.le,sub_zero]
    rfl
  have hu := norm_integral_le_of_norm_le_const ((dx_ae _ _).mono hb)
  rw [he,dx_real hh.le,sub_zero] at hu
  convert (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hh.le)) using 1
  · rw [← Real.norm_of_nonneg (inv_nonneg.mpr hh.le),← norm_smul,smul_sub,inv_smul_smul₀ hh.ne',Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  · field_simp

theorem average (hf : HolderPath 0 α (Icc 0 T) f) (hs : s ∈ Ico 0 T) :
    Tendsto (fun t => (t-s)⁻¹ • term f t (t-s)) (𝓝[>] s) (𝓝 (f s)) := by
  let C := {p : ℝ × ℝ | p.1 - p.2 ∈ Icc 0 T}
  have hc : ContinuousOn (fun p : ℝ × ℝ => kernel f p.1 p.2) C :=
    strong_apply (hf.1.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn
      (fun _ hx => hx)) continuous_snd.continuousOn
  have hm : (s, (0:ℝ)) ∈ C := by
    change s - 0 ∈ Icc 0 T
    rw [sub_zero]
    exact Ico_subset_Icc_self hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hc _ hm) (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hs.2,Ioo_mem_nhdsGT (lt_add_of_pos_right s hδ)] with t ht hu
  rw [dist_eq_norm]
  have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1.le,ht.2.le⟩
  refine lt_of_le_of_lt (average_est hf hs.1 ht' ht.1 ?_) (half_lt_self hε)
  intro r hr
  have hm' : (t,r) ∈ C :=
    lag ht.2.le (sub_le_self _ hs.1) (Ioo_subset_Icc_self hr)
  have hd' : dist (t,r) (s,(0:ℝ)) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1),
      sub_zero,abs_of_pos hr.1]
    constructor <;> linarith [hu.2,hr.2]
  have hb := hd hm' hd'
  simp only [kernel,sub_zero,S_zero,one_apply_eq_self,dist_eq_norm] at hb
  exact hb.le

theorem strong_right (x : X) (s : ℝ) :
    Tendsto (fun t => (t-s)⁻¹ • (S (t-s) (inverseX x) - inverseX x)) (𝓝[>] s) (𝓝 (-x)) := by
  have hr : Tendsto (fun t => t-s) (𝓝[>] s) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,sub_self] using ((tendsto_id (x := 𝓝 s)).sub_const s).mono_left
        (nhdsWithin_le_nhds (s := Ioi s))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht
  have he := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((generator_lower x).mono Ioi_subset_Ici_self)
  simpa only [Function.comp_def,slope_def_module,sub_zero,S_zero,one_apply_eq_self] using he.comp hr

end ThinFilm.Schauder
