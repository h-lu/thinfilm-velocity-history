module

public import Solution.Time.Closed

/-! The span used for controls is already an image. The values on the
closed interval determine the entire supported input, including its extension. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
variable {p : Setting} {w : Window} {u v : Profile} {s : ℝ}

namespace Window.Valid

theorem tau (hw : w.Valid) : 0 < w.τ := hw.1.trans hw.2.2.2.2
theorem span (hw : w.Valid) : Icc w.a w.b ⊆ w.times :=
  Icc_subset_Icc hw.2.1.le (hw.2.2.2.1.trans hw.2.2.2.2).le
theorem tail (hw : w.Valid) : w.observe ⊆ w.times :=
  Icc_subset_Icc hw.1.le le_rfl

end Window.Valid

theorem Setting.Valid.ud (hp : p.Valid) : UniqueDiffOn ℝ p.w.times :=
  uniqueDiffOn_Icc hp.1.tau

namespace Input

theorem zero (p : Setting) : Input p 0 :=
  ⟨HolderPath.zero _ _ _,by rw [tsupport_zero]; exact empty_subset _⟩

theorem vanishes (hu : Input p u) (hs : s ∉ Icc p.w.a p.w.b) : u s = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hs (hu.2 h))

theorem val (hu : Input p u) : (control p u).val = jet 2 p.α p.w.times u := by
  rw [control,dite_eq_left hu]

theorem norm (hu : Input p u) : ‖control p u‖ = ‖jet 2 p.α p.w.times u‖ :=
  congrArg Norm.norm hu.val

@[simp] theorem control_zero (p : Setting) : control p 0 = 0 := by
  apply Subtype.ext
  rw [(zero p).val,HolderPath.jet_zero]
  rfl

theorem add (hu : Input p u) (hv : Input p v) (hp : p.Valid) : Input p (u+v) :=
  ⟨hu.1.add hv.1 hp.ud,(tsupport_add u v).trans (union_subset hu.2 hv.2)⟩

theorem smul (hu : Input p u) (hp : p.Valid) (c : ℂ) : Input p (c • u) :=
  ⟨hu.1.smul hp.ud c,(tsupport_smul_subset_right (fun _ => c) u).trans hu.2⟩

theorem control_add (hu : Input p u) (hv : Input p v) (hp : p.Valid) :
    control p (u+v) = control p u + control p v := by
  apply Subtype.ext
  rw [(hu.add hv hp).val,Submodule.coe_add,hu.val,hv.val,hu.1.jet_add hv.1 hp.ud]

theorem control_smul (hu : Input p u) (hp : p.Valid) (c : ℂ) :
    control p (c • u) = c • control p u := by
  apply Subtype.ext
  rw [(hu.smul hp c).val,Submodule.coe_smul_of_tower,hu.val,hu.1.jet_smul hp.ud]

theorem recover (hu : Input p u) (hp : p.Valid) :
    slot (jet 2 p.α p.w.times u) 0 = u := by
  funext t
  by_cases ht : t ∈ p.w.times
  · exact hu.1.slot_zero ht
  · rw [hu.1.outside ht,hu.vanishes (fun h => ht (hp.1.span h))]

theorem injective (hu : Input p u) (hv : Input p v) (hp : p.Valid)
    (he : control p u = control p v) : u = v := by
  have hh := congrArg Subtype.val he
  rw [hu.val,hv.val] at hh
  rw [← hu.recover hp,← hv.recover hp,hh]

end Input

def controlSpace (p : Setting) (hp : p.Valid) : Submodule ℂ (Jet 2 ℂ) where
  carrier := jet 2 p.α p.w.times '' {u | Input p u}
  zero_mem' := ⟨0,Input.zero p,HolderPath.jet_zero⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,Input.add hu hv hp,HolderPath.jet_add hu.1 hv.1 hp.ud⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    exact ⟨c • u,Input.smul hu hp c,HolderPath.jet_smul hu.1 hp.ud c⟩

theorem control_range (hp : p.Valid) :
    (U p : Set (Jet 2 ℂ)) = jet 2 p.α p.w.times '' {u | Input p u} :=
  congrArg (fun P : Submodule ℂ (Jet 2 ℂ) => (P : Set (Jet 2 ℂ)))
    (Submodule.span_eq (controlSpace p hp))

def history {p : Setting} (x : U p) := slot x.val 0

theorem Input.history_control (hu : Input p u) (hp : p.Valid) : history (control p u) = u := by
  rw [history,hu.val,hu.recover hp]

theorem history_data (hp : p.Valid) (x : U p) :
    Input p (history x) ∧ control p (history x) = x := by
  have hx := x.property
  change x.val ∈ (U p : Set (Jet 2 ℂ)) at hx
  rw [control_range hp] at hx
  obtain ⟨u,hu,he⟩ := hx
  change Input p u at hu
  have h : control p u = x := Subtype.ext (hu.val.trans he)
  rw [← h,hu.history_control hp]
  exact ⟨hu,rfl⟩

theorem controls_closed (hp : p.Valid) : IsClosed (U p : Set (Jet 2 ℂ)) := by
  rw [control_range hp]
  apply IsSeqClosed.isClosed
  intro x y hx hy
  choose u hu he using hx
  change ∀ i, Input p (u i) at hu
  rw [← funext he] at hy
  have hl := JetLimit.exact_limit hp.1.tau (fun i => (hu i).1) hy
  refine ⟨slot y 0,⟨hl.1,closure_minimal ?_ isClosed_Icc⟩,hl.2⟩
  intro s hs
  by_contra h
  have ht := ((slotL 2 ℂ 0 s).continuous.tendsto _).comp hy
  have ht' : Tendsto (fun i => slot (jet 2 p.α p.w.times (u i)) 0 s) atTop (𝓝 (0 : ℂ)) := by
    simp_rw [(hu _).recover hp,(hu _).vanishes h]
    exact tendsto_const_nhds
  exact hs (tendsto_nhds_unique ht ht')

instance controls_complete [Fact p.Valid] : CompleteSpace (U p) :=
  (controls_closed (Fact.out : p.Valid)).completeSpace_coe

end ThinFilm
