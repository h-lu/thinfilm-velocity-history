module

public import Solution.Edge.Holder

/-! Bounded linear observations of the implicit parameter at each fixed
wet point. These approximants have one common analytic parameterization. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm.Edge
open Airy Modes Implicit Curve

variable {p : Setting} (hp : p.Valid) {t z b : ℝ}

abbrev Observed (hp : p.Valid) := Curve (obsTime hp) ℂ

def clip : PathSpace hp X →L[ℂ] Curve (obsTime hp) X :=
  linear (obsTime hp) (fun x t => ev t x) 1 (fun x => by
    rw [one_mul]
    exact Curve.bounds _ (norm_nonneg x)
      (fun _ ht => Curve.sup x (hp.1.tail ht))
      (fun _ hs _ ht => Curve.holder x (hp.1.tail hs) (hp.1.tail ht)))
    (by intros; exact map_add ..) (by intros; exact map_smul ..)

theorem eval_clip (x : PathSpace hp X) (ht : t ∈ p.w.observe) :
    ev t (clip hp x) = ev t x := by
  rw [clip,eval_linear _ _ _ _ _ _ _ ht]

def sample (z : ℝ) : Param hp →L[ℂ] Observed hp := by
  classical
  exact if hz : z ∈ Ioc 0 R then
    ((factor z : ℂ) • post (obsTime hp) (inverseJet 1 (by decide) z hz)).comp
      ((clip hp).comp ((state hp).comp (Implicit.source hp))) else 0

theorem eval_sample (y : Param hp) (hz : z ∈ Ioc 0 R) (ht : t ∈ p.w.observe) :
    ev t (sample hp z y) = S hp y z t := by
  rw [sample,dite_eq_left hz,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    eval_post _ _ ht,eval_clip hp _ ht,eval_state hp _ (hp.1.tail ht)]
  change (factor z : ℂ) * inverseJet 1 _ z hz (B (W hp y t)) = _
  rw [((W_mem hp y).1.dom (hp.1.tail ht)).eval_jet _ hz,S,scaled_eq]

def mapping (b : ℝ) (x : U p) : Observed hp := by
  classical
  exact if h : HolderPath 0 p.α p.w.observe (theta hp b (param hp x)) then
    Curve.mk (obsTime hp) _ h else 0

theorem map_val (hb : Zone b) {x : U p} (hx : ‖x‖ < radius hp) :
    (mapping hp b x).val = jet 0 p.α p.w.observe (theta hp b (param hp x)) := by
  rw [mapping,dite_eq_left (theta_bound (in_ball hp hx).1 hb).1]
  rfl

theorem eval_mapping (hb : Zone b) {x : U p} (hx : ‖x‖ < radius hp) (ht : t ∈ p.w.observe) :
    ev t (mapping hp b x) = theta hp b (param hp x) t := by
  rw [mapping,dite_eq_left (theta_bound (in_ball hp hx).1 hb).1]
  exact (theta_bound (in_ball hp hx).1 hb).1.slot_zero ht

theorem sample_limit (hb : Zone b) :
    TendstoUniformlyOn (fun z x => sample hp z (param hp x)) (mapping hp b)
      (𝓝[>] (0:ℝ)) (Metric.ball 0 (radius hp)) := by
  have he := (modulus_limit hb).mul_const (cost p hb)
  rw [zero_mul] at he
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually_lt_const hε,Ioo_mem_nhdsGT hb.1] with z h hz
  intro x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have hz' : z ∈ Ioc 0 R := ⟨hz.1,hz.2.le.trans hb.right.2⟩
  change dist (mapping hp b x).val (sample hp z (param hp x)).val < ε
  rw [map_val hp hb hx,← Curve.jet_eq (f := S hp (param hp x) z)
    (fun _ ht => eval_sample hp _ hz' ht)]
  exact (S_dist (in_ball hp hx).1 hb hz).trans_lt h

end ThinFilm.Edge
