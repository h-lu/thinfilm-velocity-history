module

public import Solution.Time.Control
public import Solution.Domain.Algebra

/-! A limit of graph-coordinate paths has a representative obtained by
solving the elliptic equation at each time. This also identifies the limit
in the independently stored second-order time jet. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {p : Setting} {W Z : Field} {t : ℝ}

namespace InE

theorem dom (h : InE p W) (ht : t ∈ p.w.times) : InD (W t) := (h.1 _ ht).1

theorem eq_iff (hW : InE p W) (hZ : InE p Z) :
    eJet p W = eJet p Z ↔ ∀ t ∈ p.w.times, EqOn (W t) (Z t) (Icc 0 R) := by
  constructor
  · intro he t ht
    have he' := (hW.2.2.eq_iff hZ.2.2).mp (congrArg Prod.snd he)
    exact (hW.dom ht).1.ext_X (hZ.dom ht).1 (he' ht)
  intro he
  have hB (t : ℝ) (ht : t ∈ p.w.times) := (hW.dom ht).B_congr (he t ht)
  have hx : EqOn (pivot W) (pivot Z) p.w.times := by
    intro t ht
    exact (hW.dom ht).inverse.symm.trans (by rw [hB t ht,(hZ.dom ht).inverse]; rfl)
  exact Prod.ext (HolderPath.jet_eq (show EqOn (graph W) (graph Z) p.w.times from fun t ht =>
    Prod.ext (hx ht) (hB t ht))) (HolderPath.jet_eq hx)

theorem closed (hp : p.Valid) : IsClosed (eJet p '' {W | InE p W}) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  choose W hw he using hx
  change ∀ i, InE p (W i) at hw
  rw [← funext he] at hy
  let G := slot y.1 0
  let F := slot y.2 0
  have hu (i : ℕ) := (hw i).2.1
  have hv (i : ℕ) := (hw i).2.2
  have hG := JetLimit.exact_limit hp.1.tau hu hy.fst_nhds
  have hF := JetLimit.exact_limit hp.1.tau hv hy.snd_nhds
  have hlim (t : ℝ) (ht : t ∈ p.w.times) :
      inverseX (G t).2 = (G t).1 ∧ (G t).1 = F t := by
    have hg : Tendsto (fun i => graph (W i) t) atTop (𝓝 (G t)) := by
      simpa only [iteratedDerivWithin_zero] using
        (JetLimit.uniform hu hy.fst_nhds (Nat.zero_le 1)).tendsto_at ht
    have hf : Tendsto (fun i => pivot (W i) t) atTop (𝓝 (F t)) := by
      simpa only [iteratedDerivWithin_zero] using
        (JetLimit.uniform hv hy.snd_nhds (Nat.zero_le 2)).tendsto_at ht
    refine ⟨?_,tendsto_nhds_unique hg.fst_nhds hf⟩
    apply tendsto_nhds_unique _ hg.fst_nhds
    exact ((inverseX.continuous.tendsto _).comp hg.snd_nhds).congr'
      (Eventually.of_forall fun i => ((hw i).dom ht).inverse)
  let Z : Field := fun t => solve (G t).2
  have hg : EqOn (graph Z) G p.w.times := by
    intro t ht
    exact Prod.ext (hlim t ht).1 (solve_B _)
  have hf : EqOn (pivot Z) F p.w.times :=
    fun t ht => (hlim t ht).1.trans (hlim t ht).2
  have hz : InE p Z :=
    ⟨fun _ _ => ⟨solve_in _,(solve_in _).memX⟩,hG.1.congr hg.symm,hF.1.congr hf.symm⟩
  exact ⟨Z,hz,Prod.ext ((HolderPath.jet_eq hg).trans hG.2) ((HolderPath.jet_eq hf).trans hF.2)⟩

end InE
end ThinFilm
