module

public import Solution.Space.Coercive
public import Solution.Space.Operations

/-! The bounded form in the coordinates of V. The test is placed in the
conjugate-linear slot of the Hilbert product. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {y v u w : Profile}

theorem form_congr (hy : InV y) (hv : InV v) (ey : EqOn y u (Icc 0 R))
    (ev : EqOn v w (Icc 0 R)) : form y v = form u w := by
  rw [form_split hy hv, form_split (hy.congr ey) (hv.congr ev),
    hy.second_congr ey, hv.second_congr ev]
  congr 2
  apply integral_congr_ae
  filter_upwards [dx_ae 0 R] with z hz
  have hz' := Ioo_subset_Icc_self hz
  rw [drift, drift, dz_congr 1 ey hz', ev hz']

theorem form_add_left (hy : InV y) (hu : InV u) (hv : InV v) :
    form (y+u) v = form y v + form u v := by
  have hd : (∫ z, drift (y+u) v z ∂dx 0 R) =
      (∫ z, drift y v z ∂dx 0 R) + ∫ z, drift u v z ∂dx 0 R := by
    rw [← integral_add (drift_integrable hy hv) (drift_integrable hu hv)]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 R] with z hz
    simp only [drift, hy.slope_add hu (Ioo_subset_Icc_self hz), Pi.add_apply, add_mul, add_div]
  rw [form_split (hy.add hu) hv, form_split hy hv, form_split hu hv, hd, hy.second_add hu,
    inner_add_right]
  ring

theorem form_add_right (hy : InV y) (hv : InV v) (hw : InV w) :
    form y (v+w) = form y v + form y w := by
  have hd : (∫ z, drift y (v+w) z ∂dx 0 R) =
      (∫ z, drift y v z ∂dx 0 R) + ∫ z, drift y w z ∂dx 0 R := by
    rw [← integral_add (drift_integrable hy hv) (drift_integrable hy hw)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [drift, Pi.add_apply, map_add, mul_add, add_div]
  rw [form_split hy (hv.add hw), form_split hy hv, form_split hy hw, hd, hv.second_add hw,
    inner_add_left]
  ring

theorem form_smul_left (hy : InV y) (hv : InV v) (s : ℂ) :
    form (s • y) v = s * form y v := by
  have hd : (∫ z, drift (s • y) v z ∂dx 0 R) = s * ∫ z, drift y v z ∂dx 0 R := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [dx_ae 0 R] with z hz
    simp only [drift, hy.slope_smul s (Ioo_subset_Icc_self hz), Pi.smul_apply, smul_eq_mul]
    ring
  rw [form_split (hy.smul s) hv, form_split hy hv, hd, hy.second_smul, inner_smul_right]
  ring

theorem form_smul_right (hy : InV y) (hv : InV v) (s : ℂ) :
    form y (s • v) = conj s * form y v := by
  have hd : (∫ z, drift y (s • v) z ∂dx 0 R) = conj s * ∫ z, drift y v z ∂dx 0 R := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [drift, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [form_split hy (hv.smul s), form_split hy hv, hd, hv.second_smul, inner_smul_left]
  ring

def pairLin : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v : V => form (profileV v) (profileV u))
    (fun u v w => (form_congr (profileV_in w) (profileV_in _) (fun _ _ => rfl)
      (profileV_add u v)).trans (form_add_right (profileV_in w) (profileV_in u) (profileV_in v)))
    (fun c u v => (form_congr (profileV_in v) (profileV_in _) (fun _ _ => rfl)
      (profileV_smul c u)).trans (form_smul_right (profileV_in v) (profileV_in u) c))
    (fun u v w => (form_congr (profileV_in _) (profileV_in u) (profileV_add v w)
      (fun _ _ => rfl)).trans (form_add_left (profileV_in v) (profileV_in w) (profileV_in u)))
    (fun c u v => (form_congr (profileV_in _) (profileV_in u) (profileV_smul c v)
      (fun _ _ => rfl)).trans (form_smul_left (profileV_in v) (profileV_in u) c))

def pairing : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  pairLin.mkContinuous₂ (Classical.choose form_bound) (by
    intro u v
    have h := (Classical.choose_spec form_bound).2 _ _ (profileV_in v) (profileV_in u)
    rw [profileV_second, profileV_second, mul_right_comm] at h
    exact h)

/-- A acts on the Hilbert form domain, before taking its part in X. -/
def formOp : V →L[ℂ] V :=
  (InnerProductSpace.continuousLinearMapOfBilin pairing).adjoint

theorem formOp_eval (u v : V) : inner ℂ v (formOp u) = form (profileV u) (profileV v) := by
  rw [formOp, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem formOp_apply (hy : InV y) (hv : InV v) :
    inner ℂ (inV v) (formOp (inV y)) = form y v :=
  (formOp_eval ..).trans (form_congr (profileV_in _) (profileV_in _) hy.profile hv.profile)

theorem formOp_coercive (u : V) : ‖u‖^2 ≤ (inner ℂ u (formOp u)).re := by
  rw [formOp_eval]
  have h := form_coercive (profileV_in u)
  rw [profileV_second] at h
  exact h

end ThinFilm
