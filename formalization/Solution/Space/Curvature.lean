module

public import Solution.Reference
public import Solution.Space.Sobolev
public import Solution.Space.Square

/-! The part of H² with both zero data at the left endpoint is completely
parametrized by its second derivative. All identities below hold on the
film, independently of the chosen values off the film. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b x : ℝ} {f g y v : Profile}

theorem prim_ae (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
    ∀ᵐ x ∂dx a b, HasDerivAt (primitive a g) (g x) x :=
  (dx_ae_iff hab).mpr (hg.ae_hasDerivAt_integral.mono fun _ hx ht => hx ht a (by simp))

theorem prim_cts (hab : a ≤ b) (hg : MemLp g 2 (dx a b)) :
    ContinuousOn (primitive a g) (Icc a b) :=
  ac_cts (prim_ac hab (memLp_interval hab hg)) hab

theorem prim_lp (hab : a ≤ b) (hg : MemLp g 2 (dx a b)) :
    MemLp (primitive a g) 2 (dx a b) := memLp_cts (prim_cts hab hg)

abbrev Flat := ↥(Lp ℂ 2 (dx 0 R))
def bend (a : ℝ) (f : Profile) : Profile := primitive a (primitive a f)

def bendJet (a : ℝ) (f : Profile) : ℕ → Profile
  | 0 => bend a f
  | 1 => primitive a f
  | _ => f

theorem bend_chain (hab : a ≤ b) (hf : MemLp f 2 (dx a b)) :
    SpatialChain 2 a b (bendJet a f) := by
  have hi := memLp_interval hab hf
  have hi' := memLp_interval hab (prim_lp hab hf)
  refine ⟨?_, ?_, hf⟩
  · intro j hj
    interval_cases j
    · exact prim_ac hab hi'
    · exact prim_ac hab hi
  · intro j hj
    interval_cases j
    · exact prim_ae hab hi'
    · exact prim_ae hab hi

theorem bend_sobolev (hab : a < b) (hf : MemLp f 2 (dx a b)) :
    Sobolev 2 a b (bend a f) :=
  (bend_chain hab.le hf).sobolev hab (fun _ _ => rfl)

theorem bend_slope (hf : MemLp f 2 (dx 0 R)) :
    EqOn (dz 1 (bend 0 f)) (primitive 0 f) (Icc 0 R) :=
  (bend_chain length_pos.le hf).eq (f := bend 0 f) length_pos (fun _ _ => rfl)
    (show 1 < 2 by decide)

theorem bend_second (hf : MemLp f 2 (dx 0 R)) : dz 2 (bend 0 f) =ᵐ[dx 0 R] f :=
  (bend_chain length_pos.le hf).ae (f := bend 0 f) length_pos (fun _ _ => rfl)
    (show 2 ≤ 2 by decide)

theorem bend_inV (hf : MemLp f 2 (dx 0 R)) (he : bend 0 f R = 0) : InV (bend 0 f) :=
  ⟨bend_sobolev length_pos hf, primitive_self ..,
    (bend_slope hf (left_mem_Icc.mpr length_pos.le)).trans (primitive_self ..), he⟩

theorem second_bend (hf : MemLp f 2 (dx 0 R)) : second (bend 0 f) = squareClass (dx 0 R) f :=
  (square_congr hf (bend_second hf).symm).symm

theorem bend_congr (h : f =ᵐ[dx a b] g) : EqOn (bend a f) (bend a g) (Icc a b) := by
  intro t ht
  exact primitive_congr ((dx_ae a b).mono fun _ hu => primitive_congr h (Ioo_subset_Icc_self hu)) ht

theorem prim_majorant (hf : MemLp f 2 (dx 0 R)) (hx : x ∈ Icc 0 R) :
    ‖bend 0 f x‖ ≤ x * primitive 0 (fun t => ‖f t‖) x := by
  have hi := (prim_cts length_pos.le hf).mono (Icc_subset_Icc le_rfl hx.2)
  have h := primitive_uniform_bound (C := primitive 0 (fun t => ‖f t‖) x)
    hx.1 (hi.intervalIntegrable_of_Icc hx.1)
  rw [sub_zero] at h
  apply h
  intro z hz
  refine (norm_primitive_le hz.1 f).trans ?_
  rw [primitive, primitive, integral_dx hz.1, integral_dx hx.1]
  exact integral_mono_measure (dx_le le_rfl hz.2) (.of_forall fun _ => norm_nonneg _)
    ((hf.norm.mono_measure (dx_le le_rfl hx.2)).integrable (by norm_num))

theorem bend_bound (hf : MemLp f 2 (dx 0 R)) (hx : x ∈ Icc 0 R) :
    ‖bend 0 f x‖ ≤ x * (√x * ‖squareClass (dx 0 R) f‖) := by
  have h := primitive_norm_bound hx hf
  rw [sub_zero] at h
  exact (prim_majorant hf hx).trans (mul_le_mul_of_nonneg_left h hx.1)

namespace InV

theorem cts (hy : InV y) : ContinuousOn y (Icc 0 R) :=
  ac_cts (Sobolev.absCont hy.1 (by decide)) length_pos.le

theorem slope_cts (hy : InV y) : ContinuousOn (dz 1 y) (Icc 0 R) :=
  hy.1.chain.cts length_pos.le (show 1 < 2 by decide)

theorem slope_mem (hy : InV y) : MemLp (dz 1 y) 2 (dx 0 R) :=
  hy.1.2.2.2 1 (by decide)

theorem curve_mem (hy : InV y) : MemLp (dz 2 y) 2 (dx 0 R) := hy.1.chain.top

theorem slope (hy : InV y) : EqOn (dz 1 y) (primitive 0 (dz 2 y)) (Icc 0 R) := by
  intro z hz
  have he := ac_primitive length_pos.le (hy.1.1 1 (by decide)) (hy.1.2.2.1 1 (by decide))
    (memLp_interval length_pos.le hy.curve_mem) hz
  change dz 1 y z = dz 1 y 0 + primitive 0 (dz 2 y) z at he
  rwa [hy.2.2.1, zero_add] at he

theorem value (hy : InV y) : EqOn y (primitive 0 (dz 1 y)) (Icc 0 R) := by
  intro z hz
  have he := ac_primitive length_pos.le (hy.1.absCont (by decide)) (hy.1.ae_first (by decide))
    (memLp_interval length_pos.le hy.slope_mem) hz
  rwa [hy.2.1, zero_add] at he

theorem bend_eq (hy : InV y) : EqOn y (bend 0 (dz 2 y)) (Icc 0 R) := by
  intro z hz
  apply (hy.value hz).trans
  exact primitive_congr ((dx_ae 0 R).mono fun _ ht => hy.slope (Ioo_subset_Icc_self ht)) hz

theorem second_ae (hy : InV y) : (second y : Profile) =ᵐ[dx 0 R] dz 2 y :=
  square_ae hy.curve_mem

theorem reconstruct (hy : InV y) : EqOn y (bend 0 (second y)) (Icc 0 R) :=
  hy.bend_eq.trans (bend_congr hy.second_ae.symm)

theorem ext_second (hy : InV y) (hv : InV v) (he : second y = second v) :
    EqOn y v (Icc 0 R) := by
  have h := hy.reconstruct
  rw [he] at h
  exact h.trans hv.reconstruct.symm

theorem slope_bound (hy : InV y) (hx : x ∈ Icc 0 R) : ‖dz 1 y x‖ ≤ √x * ‖second y‖ := by
  rw [hy.slope hx]
  simpa only [sub_zero, second] using primitive_bound hx hy.curve_mem

theorem bound (hy : InV y) (hx : x ∈ Icc 0 R) : ‖y x‖ ≤ x * (√x * ‖second y‖) := by
  rw [hy.bend_eq hx]
  exact bend_bound hy.curve_mem hx

end InV

end ThinFilm
