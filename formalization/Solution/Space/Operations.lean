module

public import Solution.Space.Dense

/-! Linear combinations of continuous representatives and their jets. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {n j : ℕ} {a b : ℝ} {y v : Profile}

theorem dz_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (j : ℕ) (h : EqOn f g (Icc 0 R)) : EqOn (dz j f) (dz j g) (Icc 0 R) :=
  iteratedDerivWithin_congr h

namespace Sobolev

theorem congr (hy : Sobolev n a b y) (hab : a < b) (he : EqOn y v (Icc a b)) :
    Sobolev n a b v :=
  hy.chain.sobolev hab (by rw [spatialJet_zero]; exact he.symm)

theorem add (hy : Sobolev n a b y) (hv : Sobolev n a b v) (hab : a < b) :
    Sobolev n a b (y+v) :=
  (hy.chain.add hv.chain).sobolev hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl)

theorem smul (hy : Sobolev n a b y) (s : ℂ) (hab : a < b) : Sobolev n a b (s • y) :=
  (hy.chain.smul s).sobolev hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl)

theorem add_jet (hy : Sobolev n a b y) (hv : Sobolev n a b v)
    (hab : a < b) (hj : j < n) :
    EqOn (spatialJet a b (y+v) j) (spatialJet a b y j + spatialJet a b v j) (Icc a b) :=
  (hy.chain.add hv.chain).eq hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl) hj

theorem smul_jet (hy : Sobolev n a b y) (s : ℂ) (hab : a < b) (hj : j < n) :
    EqOn (spatialJet a b (s • y) j) (s • spatialJet a b y j) (Icc a b) :=
  (hy.chain.smul s).eq hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl) hj

theorem add_ae (hy : Sobolev n a b y) (hv : Sobolev n a b v)
    (hab : a < b) (hj : j ≤ n) :
    spatialJet a b (y+v) j =ᵐ[dx a b] spatialJet a b y j + spatialJet a b v j :=
  (hy.chain.add hv.chain).ae hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl) hj

theorem smul_ae (hy : Sobolev n a b y) (s : ℂ) (hab : a < b) (hj : j ≤ n) :
    spatialJet a b (s • y) j =ᵐ[dx a b] s • spatialJet a b y j :=
  (hy.chain.smul s).ae hab (by simp only [spatialJet_zero]; exact fun _ _ => rfl) hj

end Sobolev

namespace InV

theorem congr (hy : InV y) (he : EqOn y v (Icc 0 R)) : InV v :=
  ⟨hy.1.congr length_pos he, (he (left_mem_Icc.mpr length_pos.le)).symm.trans hy.2.1,
   (dz_congr 1 he (left_mem_Icc.mpr length_pos.le)).symm.trans hy.2.2.1,
   (he (right_mem_Icc.mpr length_pos.le)).symm.trans hy.2.2.2⟩

theorem slope_add (hy : InV y) (hv : InV v) :
    EqOn (dz 1 (y+v)) (dz 1 y + dz 1 v) (Icc 0 R) :=
  hy.1.add_jet hv.1 length_pos (show 1 < 2 by decide)

theorem slope_smul (hy : InV y) (s : ℂ) :
    EqOn (dz 1 (s • y)) (s • dz 1 y) (Icc 0 R) :=
  hy.1.smul_jet s length_pos (show 1 < 2 by decide)

theorem add (hy : InV y) (hv : InV v) : InV (y+v) := by
  refine ⟨hy.1.add hv.1 length_pos, ?_, ?_, ?_⟩
  · simp [hy.2.1, hv.2.1]
  · rw [hy.slope_add hv (left_mem_Icc.mpr length_pos.le)]
    simp [hy.2.2.1, hv.2.2.1]
  · simp [hy.2.2.2, hv.2.2.2]

theorem smul (hy : InV y) (s : ℂ) : InV (s • y) := by
  refine ⟨hy.1.smul s length_pos, ?_, ?_, ?_⟩
  · simp [hy.2.1]
  · rw [hy.slope_smul s (left_mem_Icc.mpr length_pos.le)]
    simp [hy.2.2.1]
  · simp [hy.2.2.2]

theorem sub (hy : InV y) (hv : InV v) : InV (y-v) := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using hy.add (hv.smul (-1))

theorem zero : InV 0 := by
  simpa only [zero_smul] using (profileV_in 0).smul 0

theorem second_congr (hy : InV y) (he : EqOn y v (Icc 0 R)) : second y = second v :=
  square_congr hy.curve_mem ((dx_ae 0 R).mono fun _ hx => dz_congr 2 he (Ioo_subset_Icc_self hx))

theorem second_add (hy : InV y) (hv : InV v) : second (y+v) = second y + second v :=
  (square_congr (hy.add hv).curve_mem (hy.1.add_ae hv.1 length_pos le_rfl)).trans
    (square_add hy.curve_mem hv.curve_mem)

theorem second_smul (hy : InV y) (s : ℂ) : second (s • y) = s • second y :=
  (square_congr (hy.smul s).curve_mem (hy.1.smul_ae s length_pos le_rfl)).trans
    (square_smul s hy.curve_mem)

theorem inV_add (hy : InV y) (hv : InV v) : inV (y+v) = inV y + inV v := by
  apply Subtype.ext
  rw [(hy.add hv).val, Submodule.coe_add, hy.val, hv.val, hy.second_add hv]

theorem inV_smul (hy : InV y) (s : ℂ) : inV (s • y) = s • inV y := by
  apply Subtype.ext
  rw [(hy.smul s).val, Submodule.coe_smul_of_tower, hy.val, hy.second_smul s]

theorem inV_congr (hy : InV y) (he : EqOn y v (Icc 0 R)) : inV y = inV v :=
  Subtype.ext (hy.val.trans ((hy.second_congr he).trans (hy.congr he).val.symm))

theorem inX_add (hy : InV y) (hv : InV v) : inX (y+v) = inX y + inX v :=
  square_add hy.memX hv.memX

theorem inX_smul (hy : InV y) (s : ℂ) : inX (s • y) = s • inX y :=
  square_smul s hy.memX

end InV

theorem embedding_injective : Function.Injective embedding := by
  intro u v he
  have h := (profileV_in u).ext_X (profileV_in v) he
  simpa only [inV_profileV] using (profileV_in u).inV_congr h

end ThinFilm
