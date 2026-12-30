module

public import Solution.Domain.Local

/-! Two integrations by parts. One copy uses the actual local H⁴ jet.
The other uses the double antiderivative based at R. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a : ℝ} {y v u p g : Profile} {f : X}

theorem green (ha : a ∈ Ioo 0 R) (hv : InV v) (h₀ : VanishesTo a v)
    (hu : HOne a R u p) (hp : HOne a R p g) (hb : u R = 0) :
    (∫ z, u z * conj (dz 2 v z) ∂dx a R) = ∫ z, g z * conj (v z) ∂dx a R := by
  have he := hu.pair (hv.link₁.mono ha.1.le le_rfl ha.2.le) ha.2.le
  have hj := hp.pair (hv.link₀.mono ha.1.le le_rfl ha.2.le) ha.2.le
  have h₁ := h₀.1 (right_mem_Icc.mpr ha.1.le)
  have h₂ := h₀.2.1 (right_mem_Icc.mpr ha.1.le)
  simp only [h₁, h₂, Pi.zero_apply, hv.2.2.2, hb, map_zero, mul_zero, zero_mul, sub_zero]
    at he hj
  rw [add_comm] at he
  exact add_right_cancel (he.trans hj.symm)

theorem green_bend (ha : a ∈ Ioo 0 R) (hv : InV v) (h₀ : VanishesTo a v)
    (hg : MemLp g 2 (dx a R)) :
    (∫ z, bend R g z * conj (dz 2 v z) ∂dx a R) = ∫ z, g z * conj (v z) ∂dx a R := by
  have hp := HOne.antideriv_right ha.2.le hg
  exact green ha hv h₀ (HOne.antideriv_right ha.2.le (hp.lp ha.2.le)) hp (primitive_self ..)

theorem local_jet_ae (ha : a ∈ Ioo 0 R) (j : ℕ) (y : Profile) :
    dz j y =ᵐ[dx a R] spatialJet a R y j :=
  (dx_ae a R).mono fun _ hx => dz_local j y ha.1 hx.1

theorem InD.rhs (hy : InD y) (hB : B y = f) :
    dz 4 y =ᵐ[dx 0 R] fourthRhs y f := by
  have he := inX_ae hy.2.2.2
  change (B y : Profile) =ᵐ[dx 0 R] Bexpr y at he
  rw [hB] at he
  filter_upwards [dx_ae 0 R, he] with z hz h
  exact (fourthRhs_iff hz).mpr h.symm

theorem InD.test (hy : InD y) (hB : B y = f)
    (ha : a ∈ Ioo 0 R) (hv : InV v) (h₀ : VanishesTo a v) :
    form y v = inner ℂ (inX v) f := by
  apply (weak_local_iff hy.1 hv f ha h₀).mpr
  have h := hy.2.1 a ha
  have he : spatialJet a R y 2 R = 0 :=
    (dz_local 2 y ha.1 ha.2).symm.trans hy.2.2.1
  have ht := green ha hv h₀ (h.link (show 2 < 4 by decide)) (h.link (show 3 < 4 by decide)) he
  refine Eq.trans ?_ (ht.trans ?_)
  · apply integral_congr_ae
    filter_upwards [local_jet_ae ha 2 y] with z hz
    rw [hz]
  · apply integral_congr_ae
    filter_upwards [local_jet_ae ha 4 y, (hy.rhs hB).filter_mono (ae_mono (dx_le ha.1.le le_rfl))]
      with z hz hz'
    rw [← hz', hz]

theorem Weak.test (hy : Weak y f) (ha : a ∈ Ioo 0 R) (hp : MemLp p 2 (dx a R))
    (he : (∫ z, p z * conj (arm R z) ∂dx a R) = 0) :
    (∫ z, (dz 2 y z - bend R (fourthRhs y f) z) * conj (p z) ∂dx a R) = 0 := by
  obtain ⟨v, hv, h₀, hcurv⟩ := test_of_curvature ha hp he
  have hg := fourthRhs_mem hy.1 f ha
  have ht := (weak_local_iff hy.1 hv f ha h₀).mp (hy.2 v hv)
  rw [← green_bend ha hv h₀ hg] at ht
  have hm := (HOne.antideriv_right ha.2.le
    ((HOne.antideriv_right ha.2.le hg).lp ha.2.le)).lp ha.2.le
  have hv' := hv.curve_mem.mono_measure (dx_le ha.1.le (le_refl R))
  have h₁ : Integrable (fun z => dz 2 y z * conj (dz 2 v z)) (dx a R) :=
    (curvature_integrable hy.1 hv).mono_measure (dx_le ha.1.le le_rfl)
  have h₂ : Integrable (fun z => bend R (fourthRhs y f) z * conj (dz 2 v z)) (dx a R) :=
    hm.integrable_mul hv'.star
  rw [← sub_eq_zero, ← integral_sub h₁ h₂] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards [hcurv] with z hz
  rw [hz, sub_mul]

end ThinFilm
