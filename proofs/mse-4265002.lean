import OMAStatements.S_mse_4265002
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  subst h₂
  refine ⟨by linear_combination (-(q - 1)) * h₁ + i * h₃, ?_⟩
  rw [eq_div_iff (by positivity)]
  linear_combination (-i) * h₁