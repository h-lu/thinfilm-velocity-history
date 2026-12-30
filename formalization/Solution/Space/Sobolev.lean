module

public import Solution.Space.Primitive

/-! Recovery of the continuous jets in the definition of Sobolev from
successive absolutely continuous representatives. Only the top derivative
is identified almost everywhere. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {a b c d : ℝ} {m n j : ℕ} {f g : Profile} {G J : ℕ → Profile}

/-- Data before identifying the classical derivatives on [a,b]. -/
structure SpatialChain (n : ℕ) (a b : ℝ) (G : ℕ → Profile) : Prop where
  ac : ∀ j < n, AbsolutelyContinuousOnInterval (G j) a b
  diff : ∀ j < n, ∀ᵐ x ∂dx a b, HasDerivAt (G j) (G (j+1) x) x
  top : MemLp (G n) 2 (dx a b)

abbrev spatialJet (a b : ℝ) (f : Profile) (j : ℕ) :=
  iteratedDerivWithin j f (Icc a b)

theorem Sobolev.chain (hf : Sobolev n a b f) : SpatialChain n a b (spatialJet a b f) :=
  ⟨hf.1, hf.2.2.1, hf.2.2.2 n le_rfl⟩

theorem ac_cts {F : Type} [NormedAddCommGroup F] {u : ℝ → F}
    (h : AbsolutelyContinuousOnInterval u a b) (hab : a ≤ b) : ContinuousOn u (Icc a b) := by
  rw [← uIcc_of_le hab]
  exact h.continuousOn

theorem ac_hasDerivWithinAt (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂dx a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt f (g x) (Icc a b) x := by
  have hab := hx.1.trans hx.2
  have he : EqOn f (fun y => f a + primitive a g y) (Icc a b) :=
    fun _ hy => ac_primitive hab hf hd (hg.intervalIntegrable_of_Icc hab) hy
  exact ((primitive_deriv hg hx).const_add _).congr (fun _ hy => he hy) (he hx)

namespace SpatialChain

theorem cts (h : SpatialChain n a b G) (hab : a ≤ b) (hj : j < n) :
    ContinuousOn (G j) (Icc a b) := ac_cts (h.ac _ hj) hab

theorem lp (h : SpatialChain n a b G) (hab : a ≤ b) (hj : j ≤ n) :
    MemLp (G j) 2 (dx a b) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact h.top
  · exact memLp_cts (h.cts hab hj)

theorem point (h : SpatialChain n a b G) (hj : j + 1 < n) {x} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (G j) (G (j+1) x) (Icc a b) x :=
  ac_hasDerivWithinAt (h.ac _ (by omega)) (h.diff _ (by omega)) (h.cts (hx.1.trans hx.2) hj) hx

theorem eq (h : SpatialChain n a b G) (hab : a < b) (h₀ : EqOn f (G 0) (Icc a b))
    (hj : j < n) : EqOn (spatialJet a b f j) (G j) (Icc a b) := by
  induction j with
  | zero => simpa only [spatialJet, iteratedDerivWithin_zero] using h₀
  | succ j ih =>
    have he := ih (by omega)
    intro x hx
    rw [spatialJet, iteratedDerivWithin_succ]
    exact ((h.point hj hx).congr (fun _ ht => he ht) (he hx)).derivWithin
      (uniqueDiffOn_Icc hab x hx)

theorem ae (h : SpatialChain n a b G) (hab : a < b) (h₀ : EqOn f (G 0) (Icc a b))
    (hj : j ≤ n) : spatialJet a b f j =ᵐ[dx a b] G j := by
  cases j with
  | zero =>
    rw [spatialJet, iteratedDerivWithin_zero]
    exact (dx_ae a b).mono fun _ hx => h₀ (Ioo_subset_Icc_self hx)
  | succ j =>
    have he := h.eq hab h₀ (show j < n by omega)
    filter_upwards [dx_ae a b, h.diff j (by omega)] with x hx hd
    rw [spatialJet, iteratedDerivWithin_succ]
    have hx' := Ioo_subset_Icc_self hx
    exact (hd.hasDerivWithinAt.congr (fun _ ht => he ht) (he hx')).derivWithin
      (uniqueDiffOn_Icc hab x hx')

theorem sobolev (h : SpatialChain n a b G) (hab : a < b) (h₀ : EqOn f (G 0) (Icc a b)) :
    Sobolev n a b f := by
  refine ⟨fun i hi => (h.ac _ hi).congr ?_, ?_, ?_, fun i hi =>
    (h.lp hab.le hi).ae_eq (h.ae hab h₀ hi).symm⟩
  · rw [uIcc_of_le hab.le]
    exact (h.eq hab h₀ hi).symm
  · intro i hi hi' x hx
    rw [show iteratedDerivWithin (i+1) f (Icc a b) x = _ from h.eq hab h₀ hi' hx]
    have he := h.eq hab h₀ hi
    exact (h.point hi' hx).congr (fun _ ht => he ht) (he hx)
  · intro i hi
    filter_upwards [dx_ae a b, h.ae hab h₀ hi, h.diff i hi] with x hx he hd
    change HasDerivAt _ (spatialJet a b f (i+1) x) _
    rw [he]
    exact hd.congr_of_eventuallyEq ((h.eq hab h₀ hi).eventuallyEq_of_mem
      (Icc_mem_nhds hx.1 hx.2))

theorem mono (h : SpatialChain n a b G) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) :
    SpatialChain n c d G := by
  have hab := hac.trans (hcd.trans hdb)
  refine ⟨fun i hi => (h.ac i hi).mono ?_, fun i hi =>
    (h.diff _ hi).filter_mono (ae_mono (dx_le hac hdb)), h.top.mono_measure (dx_le hac hdb)⟩
  rw [uIcc_of_le hcd, uIcc_of_le hab]
  exact Icc_subset_Icc hac hdb

theorem add (h : SpatialChain n a b G) (k : SpatialChain n a b J) :
    SpatialChain n a b (fun j => G j + J j) := by
  refine ⟨fun i hi => (h.ac i hi).add (k.ac i hi), ?_, h.top.add k.top⟩
  intro i hi
  filter_upwards [h.diff i hi, k.diff i hi] with x hx hx'
  exact hx.add hx'

theorem smul (lam : ℂ) (h : SpatialChain n a b G) :
    SpatialChain n a b (fun j => lam • G j) :=
  ⟨fun i hi => (h.ac i hi).const_smul lam,
    fun i hi => (h.diff i hi).mono fun _ hx => hx.const_smul lam, h.top.const_smul lam⟩

end SpatialChain

theorem spatialJet_zero (f : Profile) (a b : ℝ) : spatialJet a b f 0 = f :=
  iteratedDerivWithin_zero

theorem Sobolev.mono (h : Sobolev n a b f) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c < d) :
    Sobolev n c d f :=
  (h.chain.mono hac hdb hcd.le).sobolev hcd (by rw [spatialJet_zero]; exact fun _ _ => rfl)

theorem Sobolev.absCont (h : Sobolev n a b f) (hn : 0 < n) :
    AbsolutelyContinuousOnInterval f a b := by
  simpa only [iteratedDerivWithin_zero] using h.1 0 hn

theorem Sobolev.first (h : Sobolev n a b f) (hn : 1 < n) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (spatialJet a b f 1 x) (Icc a b) x := by
  simpa only [iteratedDerivWithin_zero] using h.2.1 0 (by omega) hn x hx

theorem Sobolev.ae_first (h : Sobolev n a b f) (hn : 0 < n) :
    ∀ᵐ x ∂dx a b, HasDerivAt f (spatialJet a b f 1 x) x := by
  simpa only [iteratedDerivWithin_zero] using h.2.2.1 0 hn

end ThinFilm
