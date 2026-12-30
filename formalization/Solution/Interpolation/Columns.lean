module

public import Solution.Interpolation.Weight
public import Solution.Independent

/-! The constant displacement column and the translates of the physical
kernel. The cut makes their weighted combinations smooth on the real line. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {w : Window} {D : Finset ℝ} {k g : ℝ → ℝ} {s d : ℝ}

theorem Delays.time (hD : Delays w D) (hd : d ∈ D) : w.T+d ∈ w.observe := by
  have h := hD _ hd
  exact ⟨le_add_of_nonneg_right h.1,by linarith [h.2]⟩

theorem Window.Valid.earlier (hw : w.Valid) (hs : s ∈ Icc w.a w.b) (hd : d ∈ w.observe) :
    s < d := (hs.2.trans_lt hw.2.2.2.1).trans_le hd.1

namespace Cut

def column (w : Window) (g : ℝ → ℝ) (d s : ℝ) := g (w.T+d-s)

def combination (w : Window) (g : ℝ → ℝ) (x : Data D) (s : ℝ) :=
  x.1 + ∑ d : ↥D, x.2 d * column w g d s

theorem column_cts (hw : w.Valid) (hk : Kernel k g) (hD : Delays w D) (d : ↥D) :
    ContinuousOn (column w g d) (Icc w.a w.b) :=
  hk.analytic.continuousOn.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hs => sub_pos.mpr (hw.earlier hs (hD.time d.property)))

theorem combination_analytic (hw : w.Valid) (hk : Kernel k g) (hD : Delays w D)
    (x : Data D) (hs : s ∈ Icc w.a w.b) : AnalyticAt ℝ (combination w g x) s :=
  analyticAt_const.add (hk.translate_sum Finset.univ x.2 (fun d => d.val) w.T s
    (fun d _ => hw.earlier hs (hD.time d.property)))

theorem combination_cts (hw : w.Valid) (hk : Kernel k g) (hD : Delays w D)
    (x : Data D) : ContinuousOn (combination w g x) (Icc w.a w.b) :=
  fun _ hs => (combination_analytic hw hk hD x hs).continuousAt.continuousWithinAt

def controls (W : Cut w) (g : ℝ → ℝ) (D : Finset ℝ) : Data D →ₗ[ℝ] (ℝ → ℝ) where
  toFun x s := W.bump s * combination w g x s
  map_add' x y := by
    ext1 s
    simp only [combination,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    ext1 s
    simp only [combination,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    ring

variable (W : Cut w) (hw : w.Valid) (hk : Kernel k g) (hD : Delays w D)

def model : Family w D where
  basis := W.controls g D
  smooth x := W.product (fun _ hs =>
    (combination_analytic hw hk hD x (Ioo_subset_Icc_self hs)).contDiffAt)
  F := tsupport W.bump
  compact := W.compact
  inside := W.support
  support _ := tsupport_mul_subset_left

theorem value (x : Data D) (s : ℝ) :
    (W.model hw hk hD).basis x s = W.bump s * combination w g x s := rfl

end Cut
end ThinFilm
