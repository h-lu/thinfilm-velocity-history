module

public import Solution.Intercept

/-! The distributional identity for the lift. First insert a wet cutoff
in H. On tests vanishing to the left of the cutoff the pairing is unchanged.
The totality theorem then identifies the full V dual vector. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Lift
open Airy Modes Orbit

variable {a : ℝ} {v : Profile} {p : Setting} (hp : p.Valid)

theorem cutoff_pair (ha : a ∈ Ioo 0 R) (hv : InV v) (h₀ : VanishesTo a v) :
    inner ℂ (inX v) (far a) = wavePair v := by
  have he : (∫ z, integrand v z ∂dx 0 a) = 0 := by
    rw [← integral_zero (G := ℂ) (μ := dx 0 a)]
    apply integral_congr_ae
    filter_upwards [dx_ae _ _] with z hz
    simp [integrand,h₀.1 (Ioo_subset_Icc_self hz)]
  rw [far_pair hv ha.1]
  change _ = ∫ z, integrand v z ∂dx 0 R
  rw [← dx_split (Ioo_subset_Icc_self ha) (pair_int hv),he,zero_add]

include hp

theorem truncation (ha : a ∈ Ioo 0 R) :
    dz 4 (liftP p) =ᵐ[dx a R]
      fourthRhs (liftP p) (inX (residual p) + (3:ℂ) • far a) := by
  have hm := band_lp ha.1 le_rfl (wave_continuous.mono Ioc_subset_Icc_self)
  have he := (Represents.of_mem (residual_mem hp)).add ((Represents.of_mem hm).smul 3)
  filter_upwards [dx_ae a R,he.filter_mono (ae_mono (dx_le ha.1.le le_rfl))] with z hz hx
  apply (fourthRhs_iff (Ioo_subset_Ioo ha.1.le le_rfl hz)).mpr
  rw [far,hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,band,indicator_of_mem hz,residual]
  exact (sub_add_cancel _ _).symm

theorem test (ha : a ∈ Ioo 0 R) (hv : InV v) (h₀ : VanishesTo a v) :
    form (liftP p) v = inner ℂ (inX v) (inX (residual p)) + 3 * wavePair v := by
  rw [← cutoff_pair ha hv h₀,← inner_smul_right,← inner_add_right]
  apply (weak_local_iff (admissible hp) hv _ ha h₀).mpr
  have ht := green ha hv h₀ (smooth_link (smooth hp) ha 2)
    (smooth_link (smooth hp) ha 3) (right_jet hp 2)
  apply ht.trans
  apply integral_congr_ae
  filter_upwards [truncation hp ha] with z hz
  exact congrArg (· * _) hz

theorem operator :
    formOp (inV (liftP p)) = embedding.adjoint (inX (residual p)) + (3:ℂ) • datum := by
  apply sub_eq_zero.mp
  apply tests_total
  intro a ha v hv h₀
  rw [inner_sub_right,inner_add_right,inner_smul_right (inV v) datum (3:ℂ),data_pair hv,
    ContinuousLinearMap.adjoint_inner_right,hv.embedding,formOp_apply (admissible hp) hv,
    test hp ha hv h₀,sub_self]

theorem pair (hv : InV v) :
    form (liftP p) v = inner ℂ (inX v) (inX (residual p)) + 3 * wavePair v := by
  rw [← formOp_apply (admissible hp) hv,operator hp,inner_add_right,inner_smul_right (inV v) datum (3:ℂ),
    data_pair hv,ContinuousLinearMap.adjoint_inner_right,hv.embedding]

theorem lift_seed :
    inX (liftP p) = inverseX (inX (residual p)) + (3:ℂ) • seed := by
  have he : inV (liftP p) = weakInverse (inX (residual p)) + (3:ℂ) • stationary := by
    apply formIso.injective
    change formOp _ = formOp _
    rw [operator hp,map_add,map_smul,stationary_eq,formOp_weakInverse]
  rw [← (admissible hp).embedding,he,map_add,map_smul]
  rfl

end ThinFilm.Lift
