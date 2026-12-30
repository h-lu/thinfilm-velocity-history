module

public import Solution.Space.Curvature

/-! Identification of the span used for V with a closed hyperplane of
unweighted L². The missing direction corresponds to the boundary value at R. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b z : ℝ} {f g y v : Profile}

theorem primitive_add (hf : MemLp f 2 (dx a b)) (hg : MemLp g 2 (dx a b)) (hz : z ∈ Icc a b) :
    primitive a (f+g) z = primitive a f z + primitive a g z :=
  intervalIntegral.integral_add
    (memLp_interval hz.1 (hf.mono_measure (dx_le le_rfl hz.2)))
    (memLp_interval hz.1 (hg.mono_measure (dx_le le_rfl hz.2)))

theorem primitive_smul (s : ℂ) (f : Profile) : primitive a (s • f) = s • primitive a f := by
  ext1 t
  exact intervalIntegral.integral_smul s f

theorem bend_add (hf : MemLp f 2 (dx a b)) (hg : MemLp g 2 (dx a b)) (hz : z ∈ Icc a b) :
    bend a (f+g) z = bend a f z + bend a g z := by
  have hab := hz.1.trans hz.2
  exact (primitive_congr ((dx_ae a b).mono fun _ hx =>
    primitive_add hf hg (Ioo_subset_Icc_self hx)) hz).trans
      (primitive_add (prim_lp hab hf) (prim_lp hab hg) hz)

theorem bend_smul (s : ℂ) (f : Profile) : bend a (s • f) = s • bend a f := by
  simp only [bend, primitive_smul]

theorem flat_bend_add (f g : Flat) (hz : z ∈ Icc 0 R) :
    bend 0 (f+g : Flat) z = bend 0 f z + bend 0 g z :=
  (bend_congr (Lp.coeFn_add f g) hz).trans (bend_add (Lp.memLp f) (Lp.memLp g) hz)

theorem flat_bend_smul (s : ℂ) (f : Flat) (hz : z ∈ Icc 0 R) :
    bend 0 (s • f : Flat) z = s • bend 0 f z := by
  rw [bend_congr (Lp.coeFn_smul s f) hz, bend_smul, Pi.smul_apply]

def bendEval (z : ℝ) (hz : z ∈ Icc 0 R) : Flat →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => bend 0 f z
      map_add' := fun f g => flat_bend_add f g hz
      map_smul' := fun s f => flat_bend_smul s f hz }
    (z * √z) (by
      intro f
      change ‖bend 0 f z‖ ≤ _
      rw [mul_assoc]
      simpa only [square_repr] using bend_bound (Lp.memLp f) hz)

def endMoment := bendEval R (right_mem_Icc.mpr length_pos.le)

theorem InV.moment (hy : InV y) : endMoment (second y) = 0 :=
  (hy.reconstruct (right_mem_Icc.mpr length_pos.le)).symm.trans hy.2.2.2

theorem V_eq_ker : V = LinearMap.ker endMoment.toLinearMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact InV.moment hy
  · intro u hu
    exact Submodule.subset_span ⟨bend 0 u, bend_inV (Lp.memLp u) hu,
      (second_bend (Lp.memLp u)).trans (square_repr u)⟩

instance V.complete : CompleteSpace V := by
  have h : IsClosed (V : Set Flat) := by rw [V_eq_ker]; exact endMoment.isClosed_ker
  exact h.completeSpace_coe

def profileV (u : V) := bend 0 u.val

theorem profileV_in (u : V) : InV (profileV u) := by
  have h := (le_of_eq V_eq_ker) u.property
  exact bend_inV (Lp.memLp u.val) h

theorem InV.val (hy : InV y) : (inV y).val = second y := by
  simp only [inV, hy, dite_true]

theorem InV.norm (hy : InV y) : ‖inV y‖ = ‖second y‖ :=
  congrArg Norm.norm hy.val

theorem InV.profile (hy : InV y) : EqOn (profileV (inV y)) y (Icc 0 R) := by
  rw [profileV, hy.val]
  exact hy.reconstruct.symm

theorem profileV_second (u : V) : second (profileV u) = u.val :=
  (second_bend (Lp.memLp u.val)).trans (square_repr u.val)

@[simp] theorem inV_profileV (u : V) : inV (profileV u) = u :=
  Subtype.ext ((profileV_in u).val.trans (profileV_second u))

theorem profileV_add (u v : V) : EqOn (profileV (u+v)) (profileV u + profileV v) (Icc 0 R) :=
  fun _ hz => flat_bend_add u.val v.val hz

theorem profileV_smul (s : ℂ) (v : V) :
    EqOn (profileV (s • v)) (s • profileV v) (Icc 0 R) :=
  fun _ hz => flat_bend_smul s v.val hz

end ThinFilm
