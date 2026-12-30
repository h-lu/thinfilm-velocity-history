module

public import Solution.Regular.Twice

/-! Local gain of two derivatives on the third height derivative via the
actual constitutive relation. The denominator stays nonzero on [a,R]. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Implicit
open Airy

variable {p : Setting} {hp : p.Valid} {u : Profile} {y : Param hp} {T t a : ℝ}

theorem twice_of_links {f : Field}
    (hc : ∀ j < 3, Joint T a (fun t => dz j (f t)))
    (hl : ∀ t ∈ Icc 0 T, ∀ j < 2, HOne a R (dz j (f t)) (dz (j+1) (f t))) :
    Twice T a f := by
  have hd (j : ℕ) (hj : j < 2) : SpatialD T a (fun t => dz j (f t))
      (fun t => dz (j+1) (f t)) :=
    fun t ht _ hz => ac_hasDerivWithinAt (hl t ht j hj).ac (hl t ht j hj).diff
      ((hc _ (Nat.succ_lt_succ hj)).slice ht) hz
  have hh : Twice T a (fun t => dz 0 (f t)) :=
    ⟨_,_,hc 0 (by decide),hc 1 (by decide),hc 2 (by decide),hd 0 (by decide),hd 1 (by decide)⟩
  simpa only [dz,iteratedDerivWithin_zero] using hh

theorem q_twice (hp : p.Valid) (y : Param hp) (ha : a ∈ Ioo 0 R) :
    Twice p.w.τ a (q hp y) := by
  refine twice_of_links (fun _ hj => q_joint hp y ha (hj.trans (by decide))) ?_
  intro t _ j hj
  have hv := q_in hp y t
  interval_cases j
  · simpa only [dz,iteratedDerivWithin_zero] using hv.link₀.mono ha.1.le le_rfl ha.2.le
  exact hv.link₁.mono ha.1.le le_rfl ha.2.le

theorem Ready.recovered (h : Ready hp u y) (ha : a ∈ Ioo 0 R) :
    Twice p.w.τ a (fun t => dz 3 (Ht hp u y t)) := by
  have hh : Twice p.w.τ a (Ht hp u y) :=
    twice_of_links (fun _ hj => h.toFits.h_joint ha hj)
      (fun _ ht _ hj => h.toFits.ht_link ht ha (hj.trans (by decide)))
  have hv : Twice p.w.τ a (fun t _ => 1 + u t) :=
    Twice.time (continuousOn_const.add h.data.1.1.continuousOn)
  apply (((q_twice hp y ha).add (hv.mul hh)).div_cube hh
    (fun _ ht _ hz => h.nonzero ht (Icc_subset_Ioc ha.1 le_rfl hz))).congr
  exact fun _ ht _ hz => (h.third_eq ht (Icc_subset_Ioc ha.1 le_rfl hz)).symm

def levels (f g k : Field) : ℕ → Field
  | 0 => fun t => dz 0 (f t)
  | 1 => fun t => dz 1 (f t)
  | 2 => fun t => dz 2 (f t)
  | 3 => fun t => dz 3 (f t)
  | 4 => g
  | _ => k

theorem Ready.chain (h : Ready hp u y) (ha : a ∈ Ioo 0 R) :
    ∃ g k, (∀ j ≤ 5, Joint p.w.τ a (levels (Ht hp u y) g k j)) ∧
      ∀ t ∈ p.w.times, SpatialChain 5 a R (fun j => levels (Ht hp u y) g k j t) := by
  obtain ⟨g,k,hf,hg,hk,h₁,h₂⟩ := h.recovered ha
  refine ⟨g,k,?_,?_⟩
  · intro j hj
    interval_cases j
    · exact h.toFits.h_joint ha (show 0 < 3 by decide)
    · exact h.toFits.h_joint ha (show 1 < 3 by decide)
    · exact h.toFits.h_joint ha (show 2 < 3 by decide)
    · exact hf
    · exact hg
    · exact hk
  intro t ht
  have hl (j : ℕ) (hj : j < 5) :
      HOne a R (levels (Ht hp u y) g k j t) (levels (Ht hp u y) g k (j+1) t) := by
    interval_cases j
    · exact h.toFits.ht_link ht ha (show 0 < 3 by decide)
    · exact h.toFits.ht_link ht ha (show 1 < 3 by decide)
    · exact h.toFits.ht_link ht ha (show 2 < 3 by decide)
    · exact h₁.link hf hg ha.2 ht
    · exact h₂.link hg hk ha.2 ht
  exact ⟨fun _ hj => (hl _ hj).ac,fun _ hj => (hl _ hj).diff,(hl 4 (by decide)).mem⟩

end ThinFilm.Implicit
