import OMAStatements.S_mo_263432

open OMA.S_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg (y - 1 / 2)]
    · nlinarith [sq_nonneg (y - 1 / 2)]
    · nlinarith [sq_nonneg (x - 1 / 2)]
    · nlinarith [sq_nonneg (x - 1 / 2)]
  · intro x₁ y₁ x₂ y₂ hx₁ hx₁' hy₁ hy₁' hx₂ hx₂' hy₂ hy₂'
    have hx : (x₁ - x₂) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg
        (show 0 ≤ 1 - (x₁ - x₂) by linarith)
        (show 0 ≤ 1 + (x₁ - x₂) by linarith)]
    have hy : (y₁ - y₂) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg
        (show 0 ≤ 1 - (y₁ - y₂) by linarith)
        (show 0 ≤ 1 + (y₁ - y₂) by linarith)]
    linarith
