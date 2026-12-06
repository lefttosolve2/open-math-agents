import OMAStatements.S_mo_162753

namespace OMA.P_mo_162753

open OMA.S_mo_162753

private noncomputable def counterH : Tensor :=
  fun i j p => if i = 0 ∧ j = 0 then Real.cos (2 * Real.pi * p.2) else 0

theorem disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro hmain
  have htan : FlatUnitVolumeTangent counterH := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2))
        exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
      · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ × ℝ => (0 : ℝ))
        exact contDiff_const
      · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ × ℝ => (0 : ℝ))
        exact contDiff_const
      · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ × ℝ => (0 : ℝ))
        exact contDiff_const
    · intro i j x y
      fin_cases i <;> fin_cases j
      · constructor
        · simp [counterH]
        · simp only [counterH, and_self]
          have harg : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
          rw [harg, Real.cos_add_two_pi]
      · simp [counterH]
      · simp [counterH]
      · simp [counterH]
    · intro i j p
      fin_cases i <;> fin_cases j <;> simp [counterH]
    · intro j x y
      fin_cases j
      · simp [counterH, deriv_const]
      · simp [counterH, deriv_const]
    · have hint : (∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * y)) = 0 := by
        have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t => Real.sin (2 * Real.pi * t) / (2 * Real.pi))
              (Real.cos (2 * Real.pi * y)) y := by
          intro y _
          have h1 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) y := by
            simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
          have h2 := (Real.hasDerivAt_sin (2 * Real.pi * y)).comp y h1
          have h3 := h2.div_const (2 * Real.pi)
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          exact h3.congr_deriv (mul_div_cancel_right₀ (Real.cos (2 * Real.pi * y)) hpi)
        have hcont : IntervalIntegrable (fun y => Real.cos (2 * Real.pi * y))
            MeasureTheory.volume 0 1 :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
        simp [Real.sin_two_pi]
      simp [counterH, hint]
  have hstar := hmain counterH htan
  have hsym := hstar.2.2.1 0 1 (0, 0)
  simp [starFirst, counterH] at hsym

end OMA.P_mo_162753

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) :=
  OMA.P_mo_162753.disproof
