module

public import Solution.Space.Weak

/-! Absolute continuity calculus for the local domain proof. The endpoint
values in integration by parts always refer to the continuous representatives. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b c d : ℝ} {f g u v p q : Profile}

/-- One absolutely continuous link in a Sobolev jet, with the a.e. derivative
specified by a possibly different representative. -/
structure HOne (a b : ℝ) (u p : Profile) : Prop where
  ac : AbsolutelyContinuousOnInterval u a b
  diff : ∀ᵐ x ∂dx a b, HasDerivAt u (p x) x
  mem : MemLp p 2 (dx a b)

namespace HOne

theorem cts (h : HOne a b u p) (hab : a ≤ b) : ContinuousOn u (Icc a b) :=
  ac_cts h.ac hab

theorem lp (h : HOne a b u p) (hab : a ≤ b) : MemLp u 2 (dx a b) :=
  memLp_cts (h.cts hab)

theorem congr (h : HOne a b u p) (hab : a ≤ b) (he : EqOn u v (Icc a b))
    (hk : p =ᵐ[dx a b] q) : HOne a b v q := by
  refine ⟨h.ac.congr (by rwa [uIcc_of_le hab]), ?_, h.mem.ae_eq hk⟩
  filter_upwards [dx_ae a b, h.diff, hk] with x hx hd heq
  rw [← heq]
  exact hd.congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2))

theorem mono (h : HOne a b u p) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) :
    HOne c d u p := by
  refine ⟨h.ac.mono ?_, h.diff.filter_mono (ae_mono (dx_le hac hdb)),
    h.mem.mono_measure (dx_le hac hdb)⟩
  rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
  exact Icc_subset_Icc hac hdb

theorem add (h : HOne a b u p) (k : HOne a b v q) : HOne a b (u+v) (p+q) := by
  refine ⟨h.ac.add k.ac, ?_, h.mem.add k.mem⟩
  filter_upwards [h.diff, k.diff] with x hx hx'
  exact hx.add hx'

theorem sub (h : HOne a b u p) (k : HOne a b v q) : HOne a b (u-v) (p-q) := by
  refine ⟨h.ac.sub k.ac, ?_, h.mem.sub k.mem⟩
  filter_upwards [h.diff, k.diff] with x hx hx'
  exact hx.sub hx'

theorem smul (h : HOne a b u p) (s : ℂ) : HOne a b (s • u) (s • p) :=
  ⟨h.ac.const_smul s, h.diff.mono fun _ hx => hx.const_smul s, h.mem.const_smul s⟩

theorem star (h : HOne a b u p) : HOne a b (star u) (star p) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval h.ac,
   h.diff.mono fun _ hx => hx.star, h.mem.star⟩

theorem const (a b : ℝ) (s : ℂ) : HOne a b (fun _ => s) 0 :=
  ⟨contDiffOn_const.absolutelyContinuousOnInterval, .of_forall fun _ => hasDerivAt_const _ _,
    memLp_const (0 : ℂ)⟩

theorem antideriv (hab : a ≤ b) (h : MemLp p 2 (dx a b)) :
    HOne a b (primitive a p) p :=
  ⟨prim_ac hab (memLp_interval hab h), prim_ae hab (memLp_interval hab h), h⟩

theorem antideriv_right (hab : a ≤ b) (h : MemLp p 2 (dx a b)) :
    HOne a b (primitive b p) p := by
  apply ((antideriv hab h).sub (const a b (primitive a p b))).congr hab
  · intro x hx
    rw [Pi.sub_apply, primitive, primitive, primitive, intervalIntegral.integral_symm x b]
    have he := intervalIntegral.integral_add_adjacent_intervals
      (memLp_interval hx.1 (h.mono_measure (dx_le le_rfl hx.2)))
      (memLp_interval hx.2 (h.mono_measure (dx_le hx.1 le_rfl)))
    rw [← he]
    abel
  · simp

theorem integral (h : HOne a b u p) (hab : a ≤ b) :
    (∫ z, p z ∂dx a b) = u b - u a := by
  have he := ac_primitive hab h.ac h.diff (memLp_interval hab h.mem) (right_mem_Icc.mpr hab)
  rw [primitive, integral_dx hab] at he
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact he.symm))

theorem value (h : HOne a b u p) (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a + primitive a p x :=
  ac_primitive hab h.ac h.diff (memLp_interval hab h.mem) hx

theorem right_value (h : HOne a b u p) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u b + primitive b p x := by
  rw [primitive, intervalIntegral.integral_symm, integral_dx hx.2,
    (h.mono hx.1 le_rfl hx.2).integral hx.2]
  abel

theorem by_parts (h : HOne a b u p) (k : HOne a b v q) (hab : a ≤ b) :
    (∫ z, p z * v z ∂dx a b) + (∫ z, u z * q z ∂dx a b) =
    u b * v b - u a * v a := by
  have hi : Integrable (fun z => p z * v z) (dx a b) :=
    h.mem.integrable_mul (k.lp hab)
  have hj : Integrable (fun z => u z * q z) (dx a b) :=
    (h.lp hab).integrable_mul k.mem
  have hd : ∀ᵐ z ∂dx a b, HasDerivAt (fun z => u z * v z) (p z * v z + u z * q z) z := by
    filter_upwards [h.diff, k.diff] with z hz hz'
    exact hz.mul hz'
  have he := ac_primitive (g := fun z => p z * v z + u z * q z)
    (f := fun z => u z * v z) hab (h.ac.smul k.ac) hd
    (dx_interval hab (hi.add hj)) (right_mem_Icc.mpr hab)
  rw [primitive, integral_dx hab, integral_add hi hj] at he
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact he.symm)

theorem pair (h : HOne a b u p) (k : HOne a b v q) (hab : a ≤ b) :
    (∫ z, p z * conj (v z) ∂dx a b) + (∫ z, u z * conj (q z) ∂dx a b) =
    u b * conj (v b) - u a * conj (v a) :=
  h.by_parts k.star hab

end HOne

theorem Sobolev.link {n j : ℕ} (hu : Sobolev n a b u) (hj : j < n) :
    HOne a b (spatialJet a b u j) (spatialJet a b u (j+1)) :=
  ⟨hu.1 _ hj, hu.2.2.1 _ hj, hu.2.2.2 _ hj⟩

theorem InV.link₀ (hu : InV u) : HOne 0 R u (dz 1 u) :=
  ⟨hu.1.absCont (by decide), hu.1.ae_first (by decide), hu.slope_mem⟩

theorem InV.link₁ (hu : InV u) : HOne 0 R (dz 1 u) (dz 2 u) :=
  hu.1.link (show 1 < 2 by decide)

end ThinFilm
