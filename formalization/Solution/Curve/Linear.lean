module

public import Solution.Curve.Space

/-! Bounded operations on the full Hölder space, with exact evaluation
rules even at the two endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Curve
open ContinuousLinearMap

variable {c : Clock} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  {s t C : ℝ}

def linear (c : Clock) (f : E → ℝ → F) (C : ℝ)
    (h : ∀ x, HolderPath 0 c.α c.J (f x) ∧ ‖jet 0 c.α c.J (f x)‖ ≤ C * ‖x‖)
    (ha : ∀ x y t, t ∈ c.J → f (x+y) t = f x t + f y t)
    (hs : ∀ (a : ℂ) x t, t ∈ c.J → f (a • x) t = a • f x t) : E →L[ℂ] Curve c F :=
  LinearMap.mkContinuous
    { toFun := fun x => mk c (f x) (h x).1
      map_add' := fun x y => ext (fun t ht => by
        rw [map_add,eval_mk _ ht,eval_mk _ ht,eval_mk _ ht,ha _ _ t ht])
      map_smul' := fun a x => ext (fun t ht => by
        rw [RingHom.id_apply,map_smul,eval_mk _ ht,eval_mk _ ht,hs _ _ _ ht]) }
    C (fun x => (h x).2)

theorem eval_linear (c : Clock) (f : E → ℝ → F) (C : ℝ)
    (h : ∀ x, HolderPath 0 c.α c.J (f x) ∧ ‖jet 0 c.α c.J (f x)‖ ≤ C * ‖x‖)
    (ha : ∀ x y t, t ∈ c.J → f (x+y) t = f x t + f y t)
    (hs : ∀ (a : ℂ) x t, t ∈ c.J → f (a • x) t = a • f x t) 
    (x : E) (ht : t ∈ c.J) : ev t (linear c f C h ha hs x) = f x t :=
  eval_mk (h x).1 ht

def post (c : Clock) (A : F →L[ℂ] G) : Curve c F →L[ℂ] Curve c G :=
  linear c (fun x t => A (ev t x)) ‖A‖ (fun x => by
    have h := (data x).1.postC c.ud A
    rw [(data x).2] at h
    exact h) (by intros; simp) (by intros; simp)

theorem eval_post (A : F →L[ℂ] G) (x : Curve c F) (ht : t ∈ c.J) :
    ev t (post c A x) = A (ev t x) := by rw [post,eval_linear _ _ _ _ _ _ _ ht]

def const (c : Clock) : F →L[ℂ] Curve c F :=
  linear c (fun x _ => x) 1 (fun x => by
    rw [one_mul]
    exact HolderPath.const ..) (by intros; rfl) (by intros; rfl)

theorem eval_const (x : F) (ht : t ∈ c.J) : ev t (const c x) = x := by
  rw [const,eval_linear _ _ _ _ _ _ _ ht]

def anchor (c : Clock) : Curve c F →L[ℂ] Curve c F :=
  ContinuousLinearMap.id ℂ _ - (const c).comp (ev c.lo)

theorem eval_anchor (x : Curve c F) (ht : t ∈ c.J) :
    ev t (anchor c x) = ev t x - ev c.lo x := by
  rw [anchor,sub_apply,id_apply,comp_apply,map_sub,eval_const _ ht]

theorem anchor_zero (x : Curve c F) : ev c.lo (anchor c x) = 0 := by
  rw [eval_anchor _ (left_mem_Icc.mpr c.span.le),sub_self]

def join (c : Clock) : Curve c F × Curve c G →L[ℂ] Curve c (F × G) :=
  (post c (inl ℂ F G)).comp (fst ℂ _ _) + (post c (inr ℂ F G)).comp (snd ℂ _ _)

theorem eval_join (x : Curve c F) (y : Curve c G) (ht : t ∈ c.J) :
    ev t (join c (x,y)) = (ev t x,ev t y) := by
  simp [join,eval_post _ _ ht]

def pair (u : E →L[ℂ] Curve c F) (v : E →L[ℂ] Curve c G) :
    E →L[ℂ] Curve c (F × G) := (join c).comp (u.prod v)

theorem eval_pair (u : E →L[ℂ] Curve c F) (v : E →L[ℂ] Curve c G) (x : E) (ht : t ∈ c.J) :
    ev t (pair u v x) = (ev t (u x),ev t (v x)) := eval_join _ _ ht

end ThinFilm.Curve
