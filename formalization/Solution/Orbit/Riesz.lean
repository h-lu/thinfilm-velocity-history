module

public import Solution.Orbit.Pair

/-! Solve the stationary form equation against H and identify the
transposed evolution of this particular functional. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Orbit
open Sector
variable {v : Profile}

theorem pair_repr (hv : InV v) : wavePair (profileV (inV v)) = wavePair v := by
  apply integral_congr_ae
  filter_upwards [dx_ae 0 R] with z hz
  rw [hv.profile (Ioo_subset_Icc_self hz)]

def conjugateInput : V →ₗ[ℂ] ℂ where
  toFun u := conj (wavePair (profileV u))
  map_add' u w := by
    rw [← map_add]
    congr 1
    change _ = (∫ z, integrand (profileV u) z ∂dx 0 R) + (∫ z, integrand (profileV w) z ∂dx 0 R)
    rw [← integral_add (pair_int (profileV_in _)) (pair_int (profileV_in _))]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 R] with z hz
    simp only [integrand,profileV_add u w (Ioo_subset_Icc_self hz),Pi.add_apply,map_add,add_div]
  map_smul' s u := by
    rw [RingHom.id_apply,smul_eq_mul]
    have he : wavePair (profileV (s • u)) = conj s * wavePair (profileV u) := by
      rw [wavePair,wavePair,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [dx_ae 0 R] with z hz
      rw [profileV_smul s u (Ioo_subset_Icc_self hz),Pi.smul_apply,smul_eq_mul,map_mul,
        mul_div_assoc]
    rw [he,map_mul,starRingEnd_self_apply]

def load : V →L[ℂ] ℂ :=
  conjugateInput.mkContinuous total_bound.choose (by
    intro v
    change ‖conj (wavePair (profileV v))‖ ≤ _
    rw [Complex.norm_conj]
    have he := (total_bound.choose_spec.2 _ (profileV_in v)).2
    rw [← (profileV_in v).norm,inV_profileV] at he
    exact he)

def datum : V := (InnerProductSpace.toDual ℂ V).symm load
def stationary : V := formIso.symm datum
def seed : X := embedding stationary

theorem data_pair (hv : InV v) : inner ℂ (inV v) datum = wavePair v := by
  rw [← inner_conj_symm (𝕜 := ℂ) (inV v) datum,← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ) (x := datum),datum,
    LinearIsometryEquiv.apply_symm_apply]
  change conj (conj (wavePair (profileV (inV v)))) = _
  rw [starRingEnd_self_apply,pair_repr hv]

theorem stationary_eq : formOp stationary = datum := formIso.apply_symm_apply _

theorem transpose {t : ℝ} (ht : 0 < t) {x : X} (hv : InV v)
    (he : inX v = (S t).adjoint x) :
    inner ℂ x (D t seed) = wavePair v := by
  rw [← data_pair hv, dual_unique ht hv he,← stationary_eq,
    ← ContinuousLinearMap.adjoint_inner_left formOp,dual_form,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

end ThinFilm.Orbit
