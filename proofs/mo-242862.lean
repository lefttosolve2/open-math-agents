import OMAStatements.S_mo_242862

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  have he : (fun x : Fin 3 → ℝ => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)))
      =ᵐ[μ] (fun _ => (1 : ℂ)) := by
    filter_upwards [h] with x hx
    simp [hx]
  calc
    (∫ x, Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)) ∂μ) = ∫ _x, (1 : ℂ) ∂μ :=
      integral_congr_ae he
    _ = 1 := by simp