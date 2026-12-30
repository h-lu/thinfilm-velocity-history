module

public import Solution.Regular.Jets

/-! Two continuous spatial derivatives on a closed space-time rectangle.
Record both derivatives as witnesses, including the one-sided traces. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

def SpatialD (T a : ℝ) (f g : Field) :=
  ∀ t ∈ Icc 0 T, ∀ z ∈ Icc a R, HasDerivWithinAt (f t) (g t z) (Icc a R) z

def Twice (T a : ℝ) (f : Field) :=
  ∃ g k : Field, Joint T a f ∧ Joint T a g ∧ Joint T a k ∧ SpatialD T a f g ∧ SpatialD T a g k

variable {T a : ℝ} {f g : Field}

theorem SpatialD.link (h : SpatialD T a f g) (hf : Joint T a f) (hg : Joint T a g)
    (ha : a < R) {t : ℝ} (ht : t ∈ Icc 0 T) : HOne a R (f t) (g t) :=
  HOne.of_interior ha.le (hf.slice ht) (fun _ hz =>
    (h _ ht _ (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
    (memLp_cts (hg.slice ht))

namespace Twice

theorem congr (h : Twice T a f) (he : ∀ t ∈ Icc 0 T, EqOn (f t) (g t) (Icc a R)) :
    Twice T a g := by
  obtain ⟨d,k,hf,hd,hk,h₁,h₂⟩ := h
  exact ⟨d,k,hf.congr he,hd,hk,fun _ ht _ hz =>
    (h₁ _ ht _ hz).congr (he _ ht).symm (he _ ht hz).symm,h₂⟩

theorem time {u : Profile} (h : ContinuousOn u (Icc 0 T)) :
    Twice T a (fun t _ => u t) :=
  ⟨_,_,Joint.time h,Joint.const 0,Joint.const 0,
    fun _ _ _ _ => hasDerivWithinAt_const _ _ _,fun _ _ _ _ => hasDerivWithinAt_const _ _ _⟩

theorem add (h : Twice T a f) (j : Twice T a g) : Twice T a (fun t z => f t z + g t z) := by
  obtain ⟨d,k,hf,hd,hk,h₁,h₂⟩ := h
  obtain ⟨e,m,hg,he,hm,j₁,j₂⟩ := j
  exact ⟨_,_,hf.add hg,hd.add he,hk.add hm,fun _ ht _ hz => (h₁ _ ht _ hz).fun_add (j₁ _ ht _ hz),
    fun _ ht _ hz => (h₂ _ ht _ hz).fun_add (j₂ _ ht _ hz)⟩

theorem mul (h : Twice T a f) (j : Twice T a g) : Twice T a (fun t z => f t z * g t z) := by
  obtain ⟨d,k,hf,hd,hk,h₁,h₂⟩ := h
  obtain ⟨e,m,hg,he,hm,j₁,j₂⟩ := j
  refine ⟨_,_,hf.mul hg,(hd.mul hg).add (hf.mul he),
    ((hk.mul hg).add (hd.mul he)).add ((hd.mul he).add (hf.mul hm)),?_,?_⟩
  · exact fun _ ht _ hz => (h₁ _ ht _ hz).fun_mul (j₁ _ ht _ hz)
  exact fun _ ht _ hz => ((h₂ _ ht _ hz).fun_mul (j₁ _ ht _ hz)).fun_add
    ((h₁ _ ht _ hz).fun_mul (j₂ _ ht _ hz))

theorem inv (h : Twice T a f) (hn : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc a R, f t z ≠ 0) :
    Twice T a (fun t z => (f t z)⁻¹) := by
  obtain ⟨d,k,hf,hd,hk,h₁,h₂⟩ := h
  have hh := fun t ht z hz => pow_ne_zero 2 (hn t ht z hz)
  have hi : Joint T a (fun t z => (f t z)⁻¹) :=
    ContinuousOn.inv₀ hf (fun _ hp => hn _ hp.1 _ hp.2)
  have hc := ((Joint.const (2 : ℕ)).mul (hf.pow (2-1))).mul hd
  refine ⟨_,_,hi,hd.neg.div (hf.pow 2) hh,
    ((hk.neg.mul (hf.pow 2)).sub (hd.neg.mul hc)).div ((hf.pow 2).pow 2)
      (fun _ ht _ hz => pow_ne_zero _ (hh _ ht _ hz)),?_,?_⟩
  · exact fun _ ht _ hz => (h₁ _ ht _ hz).inv (hn _ ht _ hz)
  exact fun _ ht _ hz => (h₂ _ ht _ hz).neg.div ((h₁ _ ht _ hz).pow 2) (hh _ ht _ hz)

theorem div_cube (h : Twice T a f) (j : Twice T a g)
    (hn : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc a R, g t z ≠ 0) :
    Twice T a (fun t z => f t z / g t z ^ 3) := by
  have hi := j.inv hn
  apply (h.mul ((hi.mul hi).mul hi)).congr
  intro t _ z _
  simp only [div_eq_mul_inv,← mul_inv,show 3 = 2+1 by rfl,pow_succ,pow_zero,one_mul]

end Twice
end ThinFilm
