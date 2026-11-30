import OMAStatements.S_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  constructor
  · intro x y h
    have hx := sq_nonneg (x - 1/2)
    have hy := sq_nonneg (y - 1/2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (y - 1)]
  constructor
  · intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ hx₃ hx₄ hy₃ hy₄
    have hx : 0 ≤ (1 - (x₁ - x₂)) * (1 + (x₁ - x₂)) := by
      apply mul_nonneg <;> linarith
    have hy : 0 ≤ (1 - (y₁ - y₂)) * (1 + (y₁ - y₂)) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · norm_num