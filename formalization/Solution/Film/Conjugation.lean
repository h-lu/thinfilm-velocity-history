module

public import Solution.Film.Boundary

/-! Complex conjugation preserves the graph domain. We use real
continuous linear maps on the weighted pivot and the graph product. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {n : ℕ} {a b z : ℝ} {w : Profile}

theorem jet_star (n : ℕ) (w : Profile) (s : Set ℝ) :
    iteratedDerivWithin n (star w) s = star (iteratedDerivWithin n w s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ,ih]
    exact funext fun _ => derivWithin.star

theorem dz_star (n : ℕ) (w : Profile) (z : ℝ) :
    dz n (star w) z = conj (dz n w z) := congrFun (jet_star n w _) _

theorem Sobolev.conjugate (hw : Sobolev n a b w) (h : a < b) : Sobolev n a b (star w) := by
  have hk : SpatialChain n a b (fun j => star (spatialJet a b w j)) :=
    ⟨fun _ hj => (hw.link hj).star.ac,fun _ hj => (hw.link hj).star.diff,hw.chain.top.star⟩
  apply hk.sobolev h
  rw [spatialJet_zero]
  exact fun _ _ => rfl

theorem InV.conjugate (hw : InV w) : InV (star w) := by
  refine ⟨hw.1.conjugate Airy.length_pos,?_,?_,?_⟩
  · simp [hw.2.1]
  · simp [dz_star,hw.2.2.1]
  · simp [hw.2.2.2]

theorem Bexpr_star (w : Profile) : Bexpr (star w) = star (Bexpr w) := by
  ext1 z
  simp [Bexpr,dz_star]

theorem InD.conjugate (hw : InD w) : InD (star w) := by
  refine ⟨hw.1.conjugate,fun _ ha => (hw.2.1 _ ha).conjugate ha.2,?_,?_⟩
  · simp [dz_star,hw.2.2.1]
  rw [Bexpr_star]
  exact hw.2.2.2.star

def mirror : X →L[ℝ] X := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 weight

theorem mirror_norm : ‖mirror‖ ≤ 1 :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_compLpL_le (p := 2) (μ := weight)).trans_eq Complex.conjCLE_norm

theorem mirror_ae (x : X) : Represents (mirror x) (star (x : Profile)) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL x).filter_mono dx_weight.ae_le

theorem mirror_inX (hw : MemLp w 2 weight) : mirror (inX w) = inX (star w) := by
  apply Represents.ext _ (Represents.of_mem hw.star)
  apply (mirror_ae _).congr
  filter_upwards [inX_ae hw] with x hx
  simp [hx]

theorem mirror_smul (s : ℂ) (x : X) : mirror (s • x) = conj s • mirror x := by
  apply Represents.ext (mirror_ae _)
  apply ((mirror_ae x).smul (conj s)).congr
  filter_upwards [(Lp.coeFn_smul s x).filter_mono dx_weight.ae_le] with z hz
  simp only [Pi.star_apply,hz,Pi.smul_apply,smul_eq_mul,Complex.star_def,map_mul]

theorem InD.mirror_B (hw : InD w) : mirror (B w) = B (star w) := by
  rw [B,B,mirror_inX hw.2.2.2,Bexpr_star]

theorem mirror_solve (x : X) : EqOn (solve (mirror x)) (star (solve x)) (Icc 0 R) := by
  apply (solve_in _).unique (solve_in x).conjugate
  rw [← (solve_in x).mirror_B,solve_B,solve_B]

theorem mirror_inverse (x : X) : mirror (inverseX x) = inverseX (mirror x) := by
  rw [← solve_inX,mirror_inX (solve_in _).memX,← solve_inX]
  exact (inX_congr (solve_in _).memX
    ((dx_ae _ _).mono fun _ hz => mirror_solve x (Ioo_subset_Icc_self hz))).symm

def mirrorGraph : X × X →L[ℝ] X × X := mirror.prodMap mirror

theorem mirrorGraph_norm : ‖mirrorGraph‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,Prod.norm_def]
  have h (z : X) : ‖mirror z‖ ≤ ‖z‖ :=
    (mirror.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) mirror_norm)
  exact max_le ((h x.1).trans (norm_fst_le _)) ((h x.2).trans (norm_snd_le _))

end ThinFilm
