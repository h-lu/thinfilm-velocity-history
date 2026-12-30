module

public import Solution.Domain.Green

/-! The sole missing test direction is proportional to R-z. In
particular it contributes zero curvature at R. This recovers the natural
boundary condition from the weak identity, without assuming it. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Airy

variable {a b : ℝ} {y u p g k l : Profile} {f : X}

theorem square_eq_iff {μ : Measure ℝ} (hk : MemLp k 2 μ) (hl : MemLp l 2 μ) :
    squareClass μ k = squareClass μ l ↔ k =ᵐ[μ] l := by
  rw [square_eq hk, square_eq hl, MemLp.toLp_eq_toLp_iff]

theorem moment_orthogonal (hk : MemLp k 2 (dx a b)) (hl : MemLp l 2 (dx a b))
    (htest : ∀ p : Profile, MemLp p 2 (dx a b) →
      (∫ z, p z * conj (l z) ∂dx a b) = 0 → (∫ z, k z * conj (p z) ∂dx a b) = 0) :
    ∃ s : ℂ, k =ᵐ[dx a b] s • l := by
  have h : squareClass (dx a b) k ∈ Submodule.span ℂ {squareClass (dx a b) l} := by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ {squareClass (dx a b) l}),
      Submodule.mem_orthogonal]
    intro w hw
    have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have hlw := square_inner hl (Lp.memLp w)
    have hwk := square_inner (Lp.memLp w) hk
    rw [square_repr, he] at hlw
    rw [square_repr] at hwk
    exact hwk.trans (htest w (Lp.memLp w) hlw.symm)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨s, (square_eq_iff hk (hl.const_smul s)).mp (hs.symm.trans (square_smul s hl).symm)⟩

theorem Weak.curvature (hy : Weak y f) (ha : a ∈ Ioo 0 R) :
    ∃ u p : Profile, dz 2 y =ᵐ[dx a R] u ∧ HOne a R u p ∧
      HOne a R p (fourthRhs y f) ∧ u R = 0 := by
  have hg := fourthRhs_mem hy.1 f ha
  have hp := HOne.antideriv_right ha.2.le hg
  have hu := HOne.antideriv_right ha.2.le (hp.lp ha.2.le)
  have hk : MemLp (dz 2 y - bend R (fourthRhs y f)) 2 (dx a R) :=
    (hy.1.curve_mem.mono_measure (dx_le ha.1.le le_rfl)).sub (hu.lp ha.2.le)
  obtain ⟨s,hs⟩ := moment_orthogonal hk (arm_mem a R) (fun _ h he => hy.test ha h he)
  refine ⟨_, _, ?_, hu.add ((arm_link a R).smul s), ?_, ?_⟩
  · filter_upwards [hs] with z hz
    rw [Pi.sub_apply] at hz
    exact sub_eq_iff_eq_add'.mp hz
  · have he := hp.add (HOne.const a R (s * -1))
    rw [add_zero] at he
    exact he
  · simp [arm]

def localJet (y u p g : Profile) : ℕ → Profile
  | 0 => y
  | 1 => dz 1 y
  | 2 => u
  | 3 => p
  | _ => g

theorem local_chain (ha : a ∈ Ioo 0 R) (hy : InV y) (he : dz 2 y =ᵐ[dx a R] u)
    (hu : HOne a R u p) (hp : HOne a R p g) : SpatialChain 4 a R (localJet y u p g) := by
  have h₀ := hy.link₀.mono ha.1.le le_rfl ha.2.le
  have h₁ := (hy.link₁.mono ha.1.le le_rfl ha.2.le).congr ha.2.le (fun _ _ => rfl) he
  have hl : ∀ j < 4, HOne a R (localJet y u p g j) (localJet y u p g (j+1)) := by
    intro j hj
    interval_cases j
    · exact h₀
    · exact h₁
    · exact hu
    · exact hp
  exact ⟨fun j hj => (hl j hj).ac, fun j hj => (hl j hj).diff, hp.mem⟩

theorem Weak.recover (hy : Weak y f) (ha : a ∈ Ioo 0 R) :
    Sobolev 4 a R y ∧ dz 2 y R = 0 ∧ dz 4 y =ᵐ[dx a R] fourthRhs y f := by
  obtain ⟨u,p,he,hu,hp,hb⟩ := hy.curvature ha
  have h := local_chain ha hy.1 he hu hp
  have h₀ : EqOn y (localJet y u p (fourthRhs y f) 0) (Icc a R) := fun _ _ => rfl
  refine ⟨h.sobolev ha.2 h₀, ?_, (local_jet_ae ha 4 y).trans (h.ae ha.2 h₀ le_rfl)⟩
  rw [dz_local 2 y ha.1 ha.2]
  exact (h.eq ha.2 h₀ (show 2 < 4 by decide) (right_mem_Icc.mpr ha.2.le)).trans hb

theorem dx_local_ae {P : ℝ → Prop} (h : ∀ a ∈ Ioo 0 R, ∀ᵐ x ∂dx a R, P x) :
    ∀ᵐ x ∂dx 0 R, P x := by
  have ht : ∀ᵐ x : ℝ, ∀ q : {t : ℚ // (t : ℝ) ∈ Ioo 0 R}, x ∈ Ioo (q.val : ℝ) R → P x :=
    ae_all_iff.mpr fun q => (ae_restrict_iff' measurableSet_Ioo).mp (h _ q.property)
  rw [dx, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ht] with x hx hx'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx'.1
  exact hx ⟨q, hq, hq'.trans hx'.2⟩ ⟨hq',hx'.2⟩

theorem Weak.strong (hy : Weak y f) : InD y ∧ B y = f := by
  have he : Bexpr y =ᵐ[dx 0 R] (f : Profile) := by
    apply dx_local_ae
    intro a ha
    filter_upwards [(hy.recover ha).2.2, dx_ae a R] with z hz hz'
    exact (fourthRhs_iff ⟨ha.1.trans hz'.1, hz'.2⟩).mp hz
  have hm := (Lp.memLp f).ae_eq (he.symm.filter_mono weight_dx.ae_le)
  obtain ⟨a, ha⟩ := nonempty_Ioo.mpr length_pos
  exact ⟨⟨hy.1, fun _ h => (hy.recover h).1, (hy.recover ha).2.1, hm⟩,
    (inX_congr hm he).trans (inX_repr f)⟩

end ThinFilm
