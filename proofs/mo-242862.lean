import OMAStatements.S_mo_242862

namespace OMA.P_mo_242862
open OMA.S_mo_242862 MeasureTheory

theorem solution : ∀ (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ],
    (∀ᵐ x ∂μ, x 0 = 0) → ∀ t : ℝ,
    (∫ x, Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)) ∂μ) = 1 := by
  intro μ _ h0 t
  have heq : (fun x : Fin 3 → ℝ => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ))) =ᵐ[μ]
      fun _ => (1 : ℂ) := by
    filter_upwards [h0] with x hx
    simp [hx]
  rw [MeasureTheory.integral_congr_ae heq, MeasureTheory.integral_const]
  simp

end OMA.P_mo_242862

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := OMA.P_mo_242862.solution
