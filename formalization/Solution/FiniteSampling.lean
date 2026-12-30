module

public import Solution.Sampling.Contrast

/-! Theorem 1.1. The inverse is evaluated on the fixed extra coordinate.
The two runs share the initial wave, the terminal displacement and
the prescribed samples. The L² estimate holds for every small ε. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

/-- Theorem 1.1. The extra time is fixed in advance, even for D empty or d★ = 0.
The local branch, its trace, positive constants, common support and both
complete families are witnesses. -/
theorem finite_sampling (w : Window) (hw : w.Valid) (D : Finset ℝ) (hD : Delays w D)
    (dStar : ℝ) (hStar : dStar ∈ Ico 0 (w.τ - w.T)) (hfresh : dStar ∉ D) :
    Reference ∧ ∃ (p : Setting) (A : Branch p) (L : TraceMap p),
      p.w = w ∧ p.Valid ∧ LocalSolution A ∧ EdgeTrace A L ∧
      ∃ (c ε₀ : ℝ) (F : Set ℝ) (plus minus : ℝ → ℝ → ℝ),
        0 < c ∧ 0 < ε₀ ∧ IsCompact F ∧ F ⊆ Ioo w.a w.b ∧
        VanishesSmoothly plus ∧ VanishesSmoothly minus ∧
        ∀ ε ∈ Ioo 0 ε₀,
          Run A L F (plus ε) ∧ Run A L F (minus ε) ∧
          (∃ t ∈ Ioo w.a w.b, plus ε t ≠ minus ε t) ∧
          (∀ d ∈ D, reading L (plus ε) (w.T + d) = 0 ∧
            reading L (minus ε) (w.T + d) = 0) ∧
          reading L (plus ε) (w.T + dStar) = ε ∧
          reading L (minus ε) (w.T + dStar) = -ε ∧
          Separated A (plus ε) (minus ε) (c * ε) := by
  classical
  obtain ⟨p,rfl,hp⟩ := hw.setting
  obtain ⟨b,hb⟩ := eventually_zone.exists
  let E := insert dStar D
  have hE : Delays p.w E := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hd
    · exact hStar
    exact hD _ hd
  obtain ⟨C⟩ := Chart.build hp hb hE
  let d₀ : ↥E := ⟨dStar,Finset.mem_insert_self ..⟩
  let a : Data E := (0,fun d => if d.val = dStar then 1 else 0)
  have ha : a.2 d₀ ≠ 0 := by simp [a,d₀]
  obtain ⟨c,hc,hl⟩ := C.contrast a hb hE d₀ ha
  obtain ⟨ε₀,hε₀,hs⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hl
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  let u := fun σ : ℝ => C.historyAt (σ • a)
  have hr (σ : ℝ) (hσ : σ • a ∈ C.e.target) :
      Run (branch hp) (Edge.trace hp b) C.family.F (u σ) ∧
      reading (Edge.trace hp b) (u σ) (p.w.T+dStar) = σ ∧
      ∀ d ∈ D, reading (Edge.trace hp b) (u σ) (p.w.T+d) = 0 := by
    refine ⟨C.run hb hσ (by simp [a]),?_,?_⟩
    · exact (C.prescribed hσ d₀).trans (by simp [a,d₀])
    intro d hd
    have hne : d ≠ dStar := by rintro rfl; exact hfresh hd
    exact (C.prescribed hσ ⟨d,Finset.mem_insert_of_mem hd⟩).trans (by simp [a,hne])
  refine ⟨Airy.reference,p,branch hp,Edge.trace hp b,rfl,hp,local_solution hp,Edge.edge_trace hp hb,
    c,ε₀,C.family.F,u,(fun ε => u (-ε)),hc,hε₀,C.family.compact,C.family.inside,
    C.vanishes a (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds),C.vanishes a hn,?_⟩
  intro ε hε
  obtain ⟨hPlus,hMinus,hbound⟩ := hs hε
  obtain ⟨hu,hpPlus,hzPlus⟩ := hr ε hPlus
  obtain ⟨hv,hpMinus,hzMinus⟩ := hr (-ε) hMinus
  have hne : reading (Edge.trace hp b) (u ε) (p.w.T+dStar) ≠
      reading (Edge.trace hp b) (u (-ε)) (p.w.T+dStar) := by
    rw [hpPlus,hpMinus]
    linarith [hε.1]
  refine ⟨hu,hv,hu.histories hv hne,fun d hd => ⟨hzPlus d hd,hzMinus d hd⟩,hpPlus,hpMinus,
    hu.difference_lp hv hw,?_,hu.terminal hv hw (local_solution hp) (hE.time d₀.property) hne⟩
  rw [← Terminal.distance hp hu hv]
  exact hbound

end ThinFilm
