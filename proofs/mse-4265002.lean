import OMAStatements.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h1 h2 h3
  constructor
  · rw [← h2]
    linear_combination (-(q - 1)) * h1 + i * h3
  · field_simp
    rw [← h2]
    linear_combination (-i) * h1
