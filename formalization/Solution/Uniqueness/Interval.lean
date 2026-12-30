module

public import Solution.Uniqueness.Contraction

/-! Arbitrary comparison interval ending at τ. The offset is used only
to reduce the evolution of a difference to zero initial data. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace ThinFilm.Uniqueness
open Curve
variable {p : Setting} {s t : ℝ} {W : Field}

structure Part (p : Setting) where
  start : ℝ
  mem : start ∈ Ico 0 p.w.τ

def whole (hp : p.Valid) : Part p := ⟨0,⟨le_rfl,hp.1.tau⟩⟩
def tail (hp : p.Valid) : Part p := ⟨p.w.T,⟨hp.1.1.le,hp.1.2.2.2.2⟩⟩

variable (hp : p.Valid) (b : Part p)

def clock : Clock := ⟨0,p.w.τ-b.start,p.α,sub_pos.mpr b.mem.2,hp.2.1⟩

theorem initial : (0:ℝ) ∈ (clock hp b).J := left_mem_Icc.mpr (clock hp b).span.le

theorem part_map : MapsTo (fun s => b.start+s) (clock hp b).J p.w.times := by
  intro r hr
  exact ⟨add_nonneg b.mem.1 hr.1, (le_sub_iff_add_le'.mp hr.2)⟩

theorem part_mem (h : t ∈ Icc b.start p.w.τ) : t-b.start ∈ (clock hp b).J :=
  ⟨sub_nonneg.mpr h.1,sub_le_sub h.2 le_rfl⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F} {g : F}

theorem part_d (h : HasDerivWithinAt f g p.w.times (b.start+t)) :
    HasDerivWithinAt (fun s => f (b.start+s)) g (clock hp b).J t := by
  have h' := h.scomp t (h := fun t => b.start+t)
    ((hasDerivAt_id' t).const_add b.start).hasDerivWithinAt (part_map hp b)
  rwa [one_smul] at h'

theorem part_bound (h : HolderPath 0 p.α p.w.times f) :
    HolderPath 0 p.α (clock hp b).J (fun s => f (b.start+s)) ∧
    ‖jet 0 p.α (clock hp b).J (fun s => f (b.start+s))‖ ≤ ‖jet 0 p.α p.w.times f‖ := by
  apply Curve.bounds (clock hp b) (norm_nonneg _)
  · exact fun _ ht => h.sup (part_map hp b ht)
  intro t ht s hs
  have k := h.holder (part_map hp b ht) (part_map hp b hs)
  rwa [iteratedDerivWithin_zero,add_sub_add_left_eq_sub] at k

end

def state (hw : InE p W) : Curve (clock hp b) X :=
  Curve.mk _ _ (part_bound hp b (((hw.Bw_holder hp).1.lower (fullTime hp)).1)).1

theorem eval_state (hw : InE p W) (ht : t ∈ (clock hp b).J) :
    ev t (state hp b hw) = B (W (b.start+t)) :=
  eval_mk (part_bound hp b (((hw.Bw_holder hp).1.lower (fullTime hp)).1)).1 ht

theorem state_norm (hw : InE p W) :
    ‖state hp b hw‖ ≤ (fullTime hp).cost * eNorm p W := by
  have h := hw.Bw_holder hp
  have k := h.1.lower (fullTime hp)
  exact (part_bound hp b k.1).2.trans (k.2.trans
    (mul_le_mul_of_nonneg_left (h.2.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (fullTime hp).cost_pos.le))

theorem state_d (hw : InE p W) (ht : t ∈ (clock hp b).J) :
    HasDerivWithinAt (fun s => inverseX (ev s (state hp b hw)))
      (derivWithin (pivot W) p.w.times (b.start+t)) (clock hp b).J t := by
  have he (s : ℝ) (hs : s ∈ (clock hp b).J) :
      inverseX (ev s (state hp b hw)) = pivot W (b.start+s) := by
    rw [eval_state hp b hw hs]
    exact (hw.dom (part_map hp b hs)).inverse
  exact (part_d hp b (hw.2.2.has (by decide) (part_map hp b ht))).congr he (he _ ht)

def nr (a : Curve (clock hp b) ℂ) (x : Curve (clock hp b) X) :=
  ((Lift.poly hp).lift (clock hp b)).rem (join (clock hp b) (a,x))

theorem nr_eval (a : Curve (clock hp b) ℂ) (hw : InE p W)
    (ht : t ∈ (clock hp b).J) :
    ev t (nr hp b a (state hp b hw)) =
      (Lift.poly hp).rem (ev t a,B (W (b.start+t))) := by
  rw [nr,(Lift.poly hp).eval_rem _ ht,eval_join _ _ ht,eval_state hp b hw ht]

end ThinFilm.Uniqueness
