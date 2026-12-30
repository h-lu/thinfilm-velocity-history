module

public import Solution.LocalInverse
public import Solution.Redistribution

/-! Realize each small zero-displacement datum by a smooth supported
speed perturbation, with a physical film and the actual one-sided limits. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Implicit Modes

variable {p : Setting} {hp : p.Valid} {b : ℝ} {D : Finset ℝ}

namespace Chart
variable (C : Chart hp b D) {y : Data D}

def historyAt (y : Data D) := C.family.basis (C.e.symm y)
def coordinate (y : Data D) := C.family.coordinates hp (C.e.symm y)

theorem coord (y : Data D) :
    C.coordinate y = control p (complexify (C.historyAt y)) := rfl

theorem inv_zero : C.e.symm 0 = 0 := by
  have h := C.e.left_inv C.src
  rwa [C.zero] at h

theorem coeff_lim : Tendsto C.e.symm (𝓝 0) (𝓝 0) := by
  have h := (C.inverse 0 C.tgt).continuousAt.tendsto
  rwa [C.inv_zero] at h

theorem coord_lim : Tendsto C.coordinate (𝓝 0) (𝓝 0) := by
  have h := (C.family.coordinates hp).continuous.tendsto 0
  rw [C.family.coord_zero] at h
  exact h.comp C.coeff_lim

theorem small (hy : y ∈ C.e.target) :
    Small (branch hp) (complexify (C.historyAt y)) :=
  (C.valid _ (C.e.map_target hy)).1

theorem data_eq (hy : y ∈ C.e.target) :
    dataMap (Edge.trace hp b) D (C.historyAt y) = y :=
  (C.valid _ (C.e.map_target hy)).2.symm.trans (C.e.right_inv hy)

theorem prescribed (hy : y ∈ C.e.target) (d : ↥D) :
    reading (Edge.trace hp b) (C.historyAt y) (p.w.T + d.val) = y.2 d :=
  congrArg (fun x : Data D => x.2 d) (C.data_eq hy)

theorem run (hb : Zone b) (hy : y ∈ C.e.target) (hz : y.1 = 0) :
    Run (branch hp) (Edge.trace hp b) C.family.F (C.historyAt y) := by
  have hs : SmoothInput p.w (C.historyAt y) := C.family.smooth _
  have h := physical hp (C.small hy)
  have h₀ : (∫ t in (0:ℝ)..p.w.T, C.historyAt y t) = 0 :=
    (congrArg Prod.fst (C.data_eq hy)).trans hz
  have h₁ := h₀
  rw [hs.after hp.1 hp.1.2.2.2.1.le] at h₁
  refine ⟨hs,C.family.support _,C.small hy,?_,h₀,hs.position_eq hp.1 h₁ hp.1.2.2.2.1.le,
    fun t ht => ⟨hs.outside (fun hw => ht.not_gt hw.2),hs.position_eq hp.1 h₁ ht⟩,
    ⟨fun _ ht _ hx => ⟨h.ht_cast ht hx,h.q_cast ht hx⟩,h.film,h.balance,h.leading⟩,
    Edge.physical_trace hp hb (C.small hy)⟩
  intro t
  by_cases ht : t ∈ Ioo p.w.a p.w.b
  · exact h.speed ⟨(hp.1.2.1.trans ht.1).le,((ht.2.trans hp.1.2.2.2.1).trans hp.1.2.2.2.2).le⟩
  rw [hs.outside ht,add_zero]
  exact one_pos

end Chart
end ThinFilm
