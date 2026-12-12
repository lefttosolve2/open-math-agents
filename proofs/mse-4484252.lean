import OMAStatements.S_mse_4484252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4484252.main := by
  ext y
  simp only [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨x, rfl⟩
    nlinarith [sq_nonneg (x + 3 / 2)]
  · intro hy
    refine ⟨-3 / 2 + Real.sqrt (y + 1 / 4), ?_⟩
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ y + 1 / 4 by linarith)
    linear_combination h
