module

public import Solution.Film.Conjugation

/-! The same E ball is preserved under reflection in the real
subspace. Real velocities give a conjugation-invariant equation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {p : Setting} {t : ℝ} {W : Field} {u : ℝ → ℝ}

theorem InE.mirror_pivot (hw : InE p W) :
    EqOn (pivot (star W)) (fun t => mirror (pivot W t)) p.w.times :=
  fun _ ht => (mirror_inX (hw.dom ht).memX).symm

theorem InE.mirror_graph (hw : InE p W) :
    EqOn (graph (star W)) (fun t => mirrorGraph (graph W t)) p.w.times :=
  fun _ ht => Prod.ext (hw.mirror_pivot ht) (hw.dom ht).mirror_B.symm

theorem InE.conjugate (hw : InE p W) (hp : p.Valid) :
    InE p (star W) ∧ eNorm p (star W) ≤ eNorm p W := by
  have hg := hw.2.1.post hp.ud mirrorGraph
  have hv := hw.2.2.post hp.ud mirror
  refine ⟨⟨fun t ht => ⟨(hw.dom ht).conjugate,(hw.dom ht).conjugate.memX⟩,
    hg.1.congr hw.mirror_graph.symm,hv.1.congr hw.mirror_pivot.symm⟩,?_⟩
  simp only [eNorm,eJet,HolderPath.jet_eq hw.mirror_graph,HolderPath.jet_eq hw.mirror_pivot]
  exact add_le_add (hg.2.trans (mul_le_of_le_one_left (norm_nonneg _) mirrorGraph_norm))
    (hv.2.trans (mul_le_of_le_one_left (norm_nonneg _) mirror_norm))

theorem InE.mirror_d (hw : InE p W) (hp : p.Valid) (ht : t ∈ p.w.times) :
    derivWithin (pivot (star W)) p.w.times t =
      mirror (derivWithin (pivot W) p.w.times t) :=
  ((mirror.hasFDerivAt.comp_hasDerivWithinAt t (hw.2.2.has (by decide) ht)).congr
    hw.mirror_pivot (hw.mirror_pivot ht)).derivWithin (hp.ud _ ht)

theorem real_root (ht : 0 < 1+u t) :
    speedRoot (complexify u) t = ↑((1+u t)^(1/3:ℝ)) := by
  rw [Complex.ofReal_cpow ht.le]
  simp [speedRoot,complexify]

theorem mirror_P (hp : p.Valid) : mirror (inX (liftP p)) = inX (liftP p) := by
  rw [mirror_inX (Lift.admissible hp).memX]
  congr 1
  ext1 z
  simp [liftP]

theorem mirror_excess (p : Setting) (W : Field) (h : 0 < 1+u t) :
    excess p (complexify u) (star W) t = star (excess p (complexify u) W t) := by
  ext1 z
  simp [excess,liftP,real_root h]

theorem mirror_height (p : Setting) (W : Field) (h : 0 < 1+u t) :
    height p (complexify u) (star W) t = star (height p (complexify u) W t) := by
  ext1 z
  rw [height,mirror_excess p W h,dz_star]
  simp [height]

theorem mirror_flux (p : Setting) (W : Field) (h : 0 < 1+u t) :
    flux (complexify u) (height p (complexify u) (star W)) t =
      star (flux (complexify u) (height p (complexify u) W) t) := by
  ext1 z
  rw [flux,mirror_height p W h,dz_star]
  simp [flux,complexify]

theorem Solves.conjugate (hw : Solves p (complexify u) W) (hp : p.Valid)
    (hu : ∀ t ∈ p.w.times, 0 < 1+u t) : Solves p (complexify u) (star W) := by
  refine ⟨(hw.1.conjugate hp).1,fun _ hz => by simp [hw.2.1 hz],fun t ht => ?_⟩
  have he : EqOn (star (speedRoot (complexify u))) (speedRoot (complexify u)) p.w.times := by
    intro s hs
    simp [real_root (hu s hs)]
  have hd : conj (derivWithin (speedRoot (complexify u)) p.w.times t) =
      derivWithin (speedRoot (complexify u)) p.w.times t := by
    have h := derivWithin_congr he (he ht)
    exact (derivWithin.star (f := speedRoot (complexify u)) (s := p.w.times) (x := t)).symm.trans h
  obtain ⟨hm,hq⟩ := hw.2.2 t ht
  rw [mirror_flux p W (hu t ht),hw.1.mirror_d hp ht,← mirror_inX hm]
  have hx := congrArg mirror hq
  rw [map_add,map_add,map_zero,mirror_smul,hd,mirror_P hp] at hx
  exact ⟨hm.star,hx⟩

end ThinFilm
