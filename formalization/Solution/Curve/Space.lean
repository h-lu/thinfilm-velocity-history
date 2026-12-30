module

public import Solution.Lift.Flux

/-! Closed Hölder paths on any of the three time intervals. These are
subspaces of the same jets as in the frozen statements, with the same norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

structure Clock where
  lo : ℝ
  hi : ℝ
  α : ℝ
  span : lo < hi
  exponent : α ∈ Ioo 0 1

def Clock.J (c : Clock) := Icc c.lo c.hi

theorem Clock.ud (c : Clock) : UniqueDiffOn ℝ c.J := uniqueDiffOn_Icc c.span

variable {p : Setting}

def fullTime (hp : p.Valid) : Clock := ⟨0,p.w.τ,p.α,hp.1.tau,hp.2.1⟩
def obsTime (hp : p.Valid) : Clock := ⟨p.w.T,p.w.τ,p.α,hp.1.2.2.2.2,hp.2.1⟩
def tailTime (hp : p.Valid) : Clock :=
  ⟨0,p.w.τ-p.w.T,p.α,sub_pos.mpr hp.1.2.2.2.2,hp.2.1⟩

def curves (c : Clock) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] : Submodule ℂ (Jet 0 F) where
  carrier := jet 0 c.α c.J '' {f | HolderPath 0 c.α c.J f}
  zero_mem' := ⟨0,HolderPath.zero ..,HolderPath.jet_zero⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,HolderPath.add hf hg c.ud,HolderPath.jet_add hf hg c.ud⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨a • f,HolderPath.smul hf c.ud a,HolderPath.jet_smul hf c.ud a⟩

abbrev Curve (c : Clock) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] := ↥(curves c F)

namespace Curve
variable {c : Clock} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {s t C : ℝ} {f : ℝ → F}

instance complete [CompleteSpace F] : CompleteSpace (Curve c F) :=
  (show IsClosed (curves c F : Set (Jet 0 F)) from jet_closed _ _ c.span _).completeSpace_coe

def mk (c : Clock) (f : ℝ → F) (hf : HolderPath 0 c.α c.J f) : Curve c F :=
  ⟨jet 0 c.α c.J f, f,hf,rfl⟩

def ev (t : ℝ) : Curve c F →L[ℂ] F := (slotL 0 F 0 t).comp (curves c F).subtypeL

def path (x : Curve c F) (t : ℝ) := ev t x

theorem eval_mk (h : HolderPath 0 c.α c.J f) (ht : t ∈ c.J) :
    ev t (mk c f h) = f t := h.slot_zero ht

theorem data (x : Curve c F) :
    HolderPath 0 c.α c.J (path x) ∧ jet 0 c.α c.J (path x) = x.val := by
  obtain ⟨f,hf,he⟩ := x.property
  change HolderPath 0 c.α c.J f at hf
  have hv : EqOn f (path x) c.J := by
    intro s hs
    change f s = slot x.val 0 s
    rw [← he,hf.slot_zero hs]
  exact ⟨hf.congr hv,(HolderPath.jet_eq hv.symm).trans he⟩

theorem ext {x y : Curve c F} (h : ∀ t ∈ c.J, ev t x = ev t y) : x = y :=
  Subtype.ext ((data x).2.symm.trans ((HolderPath.jet_eq
    (show EqOn (path x) (path y) c.J from h)).trans (data y).2))

theorem jet_eq {x : Curve c F} (h : ∀ t ∈ c.J, ev t x = f t) :
    jet 0 c.α c.J f = x.val :=
  (HolderPath.jet_eq (show EqOn (path x) f c.J from h).symm).trans (data x).2

theorem sup (x : Curve c F) (ht : t ∈ c.J) : ‖ev t x‖ ≤ ‖x‖ := by
  have h := (data x).1.sup ht
  rw [(data x).2] at h
  exact h

theorem holder (x : Curve c F) (hs : s ∈ c.J) (ht : t ∈ c.J) :
    ‖ev s x - ev t x‖ ≤ ‖x‖ * |s-t|^c.α := by
  have h := (data x).1.holder hs ht
  rw [(data x).2,iteratedDerivWithin_zero] at h
  exact h

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem bounds (c : Clock) (hC : 0 ≤ C) (hs : ∀ t ∈ c.J, ‖f t‖ ≤ C)
    (hd : ∀ t ∈ c.J, ∀ s ∈ c.J, ‖f t - f s‖ ≤ C * |t-s|^c.α) :
    HolderPath 0 c.α c.J f ∧ ‖jet 0 c.α c.J f‖ ≤ C := by
  apply HolderPath.of_bounds _ hC
  · intro j hj
    rw [Nat.eq_zero_of_le_zero hj,iteratedDerivWithin_zero]
    exact hs
  · rwa [iteratedDerivWithin_zero]
  · rw [Nat.cast_zero,contDiffOn_zero]
    exact modulus_continuous c.exponent.1 hd

end Curve
end ThinFilm
