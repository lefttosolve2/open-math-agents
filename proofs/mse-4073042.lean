import OMAStatements.S_mse_4073042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4073042.main := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 9 / 10 by norm_num)
  constructor
  · refine ⟨Real.sqrt (9 / 10), -Real.sqrt (9 / 10), ?_, ?_⟩
    · nlinarith [h]
    · nlinarith [h]
  · rintro s ⟨x, y, hxy, rfl⟩
    nlinarith [sq_nonneg (x + y)]
