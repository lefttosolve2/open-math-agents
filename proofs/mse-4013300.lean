import OMAStatements.S_mse_4013300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4013300.main := by
  constructor
  · exact ⟨-1, by norm_num⟩
  · rintro y ⟨x, rfl⟩
    have hd : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (x + 1)]
