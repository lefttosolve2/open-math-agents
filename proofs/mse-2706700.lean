import OMAStatements.S_mse_2706700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2706700.main := by
  constructor
  · exact ⟨(4, -1), by norm_num⟩
  · rintro y ⟨p, rfl⟩
    dsimp only
    nlinarith [sq_nonneg (p.1 + 2 * p.2 - 2), sq_nonneg (p.2 + 1)]
