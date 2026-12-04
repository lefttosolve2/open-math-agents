import OMAStatements.S_mo_242862

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  have he : (fun x => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ))) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [integral_congr_ae he]
  simp
