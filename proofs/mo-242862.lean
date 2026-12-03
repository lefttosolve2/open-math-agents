import OMAStatements.S_mo_242862

-- Problem: Decay of the Fourier transform of a surface area measure
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_242862.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_242862.main := by
  intro μ _ h t
  have hae : (fun x : Fin 3 → ℝ => Complex.exp (Complex.I * ((t * x 0 : ℝ) : ℂ)))
      =ᵐ[μ] fun _ => (1 : ℂ) := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [MeasureTheory.integral_congr_ae hae]
  simp
