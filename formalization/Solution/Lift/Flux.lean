module

public import Solution.Lift.Height

/-! Exact conversion of the physical flux to the activated polynomial.
This also applies to every competing remainder in the audited definition. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm
open Modes Airy

theorem speedRoot_cube (u : Profile) (t : ℝ) : speedRoot u t ^ 3 = 1 + u t := by
  simp [speedRoot,one_div]

namespace Lift

variable {p : Setting} {w : Profile} {z : ℝ}

theorem wave_cube (hz : z ∈ Ioc 0 R) :
    wave z ^ 3 * dz 3 wave z = wave z := by
  rw [wave_dz _ hz,wave]
  have h := wave_eq hz
  exact_mod_cast (by rw [pow_succ,mul_right_comm,h,one_mul] :
    H z ^ 3 * dz 3 H z = H z)

theorem third_expr (a : ℂ) (hw : InD w) (hz : z ∈ Ioc 0 R) :
    wave z ^ 3 * spatial p a w 3 z =
      wave z * (1 + a - 2 * ratio p (a,B w) z) + (a * residual p z + Bexpr w z) := by
  have h : wave z * ratio p (a,B w) z = a * (dz 1 (liftP p) z - wave z) + dz 1 w z := by
    rw [ratio,mul_div_cancel₀ _ (wave_ne hz)]
    simp only [numerator, delta, dz_congr 1 hw.solve_eq (Ioc_subset_Icc_self hz)]
  change wave z ^ 3 * (dz 3 wave z + (a * dz 4 (liftP p) z + dz 4 w z)) =
    _ + (a * (wave z ^ 3 * dz 4 (liftP p) z + 2 * dz 1 (liftP p) z - 3 * wave z) +
      (wave z ^ 3 * dz 4 w z + 2 * dz 1 w z))
  linear_combination wave_cube hz + 2 * h

theorem cancel (l r H L h d : ℂ) (he : h = H * (l+r))
    (hd : H^3*d = H * (l-2*r) + L) :
    (l+r)^3 * L - H*r^2*(l+r)*(3*l+2*r) = h^3*d - l^3*h := by
  rw [he,mul_pow,mul_right_comm (H^3),hd]
  ring

theorem rep (hp : p.Valid) (a : ℂ) (hw : InD w) :
    Represents ((poly hp).total (a,B w))
      (fun z => ht p a w z ^ 3 * dz 3 (ht p a w) z - (1+a)^3 * ht p a w z) := by
  apply (total_rep hp (a,B w) (f := Bexpr w) (Represents.of_mem hw.2.2.2)).congr
  filter_upwards [dx_ae 0 R,third_ae hp a hw] with z h he
  have hz := Ioo_subset_Ioc_self h
  have hs : scale p (a,B w) z = (1+a) + ratio p (a,B w) z := (add_assoc ..).symm
  rw [hs, he]
  exact cancel _ _ _ _ _ _ ((scale_eq hp _ hw hz).trans (congrArg _ hs)) (third_expr a hw hz)

theorem flux_rep (hp : p.Valid) {W : Field} (u : Profile) {t : ℝ} (hw : InD (W t)) :
    Represents ((poly hp).total (speedRoot u t - 1,B (W t))) (flux u (height p u W) t) := by
  have h := rep hp (speedRoot u t - 1) hw
  rw [add_sub_cancel, speedRoot_cube] at h
  exact h

theorem equation (hp : p.Valid) (u : Profile) (W : Field) (h : InE p W)
    (h₀ : EqOn (W 0) 0 (Icc 0 R)) :
    Solves p u W ↔ ∀ t ∈ p.w.times,
      parabolic p W t + derivWithin (speedRoot u) p.w.times t • inX (liftP p) +
        (speedRoot u t - 1) • inX (residual p) +
        (poly hp).rem (speedRoot u t - 1, B (W t)) = 0 := by
  have eq (t : ℝ) (ht : t ∈ p.w.times) :
      parabolic p W t + derivWithin (speedRoot u) p.w.times t • inX (liftP p) +
        (speedRoot u t - 1) • inX (residual p) +
        (poly hp).rem (speedRoot u t - 1, B (W t)) =
      derivWithin (pivot W) p.w.times t + derivWithin (speedRoot u) p.w.times t • inX (liftP p) +
        inX (flux u (height p u W) t) := by
    rw [(flux_rep hp u (h.1 t ht).1).eq,FluxPolynomial.rem,parabolic]
    change _ + (_ - ((speedRoot u t - 1) • inX (residual p) + B (W t))) = _
    abel
  exact ⟨fun k t ht => (eq t ht).trans (k.2.2 t ht).2,fun k =>
    ⟨h,h₀,fun t ht => ⟨(flux_rep hp u (h.1 t ht).1).mem,(eq t ht).symm.trans (k t ht)⟩⟩⟩

end Lift
end ThinFilm
