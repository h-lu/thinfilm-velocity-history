module

public import Solution.Interpolation.Gram

/-! The displacement is a linear moment on every smooth control family.
Its vanishing fixes the position for the full time interval after b. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal ComplexConjugate

namespace ThinFilm

variable {w : Window} {D : Finset ℝ} {u : ℝ → ℝ} {t : ℝ}

theorem SmoothInput.outside (h : SmoothInput w u) (ht : t ∉ Ioo w.a w.b) :
    u t = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@h.2.2 t) ht)

theorem SmoothInput.after (h : SmoothInput w u) (hw : w.Valid) (ht : w.b ≤ t) :
    (∫ s in (0:ℝ)..t, u s) = ∫ s, u s ∂dx w.a w.b := by
  have ht' : 0 ≤ t := (hw.2.1.trans hw.2.2.1).le.trans ht
  have he (a b : ℝ) (hh : Ioo w.a w.b ⊆ Ioo a b) :
      (∫ s in Ioo a b, u s) = ∫ s, u s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => h.outside (mt (@hh s) hs)
  rw [intervalIntegral.integral_of_le ht',← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo,
    dx,he 0 t (Ioo_subset_Ioo hw.2.1.le ht),he _ _ Subset.rfl]

theorem SmoothInput.position_eq (h : SmoothInput w u) (hw : w.Valid)
    (h₀ : (∫ s, u s ∂dx w.a w.b) = 0) (ht : w.b ≤ t) : position u t = t := by
  rw [position,intervalIntegral.integral_add intervalIntegrable_const
    (h.1.continuous.intervalIntegrable ..),h.after hw ht,h₀,intervalIntegral.integral_const]
  simp

namespace Family
variable (B : Family w D)

def displacement : Data D →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun x := ∫ s, B.basis x s ∂dx w.a w.b
      map_add' x y := by
        rw [map_add]
        exact integral_add (cts_dx (B.smooth x).1.continuous.continuousOn)
          (cts_dx (B.smooth y).1.continuous.continuousOn)
      map_smul' a x := by
        rw [map_smul,RingHom.id_apply]
        simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul] }

theorem displacement_eq (hw : w.Valid) (x : Data D) :
    B.displacement x = ∫ s in (0:ℝ)..w.T, B.basis x s :=
  ((B.smooth x).after hw hw.2.2.2.1.le).symm

end Family
end ThinFilm
