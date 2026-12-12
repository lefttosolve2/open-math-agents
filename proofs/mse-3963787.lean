import OMAStatements.S_mse_3963787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3963787.main := by
  constructor
  · exact ⟨2, 4, 4, by norm_num, by norm_num⟩
  · rintro t ⟨x, y, z, hs, rfl⟩
    have h100 : (x + y + z) ^ 2 = 100 := by rw [hs]; norm_num
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg (2 * x - z), sq_nonneg (y - z), h100]
