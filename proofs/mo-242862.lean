import OMAStatements.S_mo_242862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  have h1 : (fun x : Fin 3 → ℝ => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)))
      =ᵐ[μ] fun _ => (1 : ℂ) := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [MeasureTheory.integral_congr_ae h1]
  simp
