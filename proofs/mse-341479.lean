import OMAStatements.S_mse_341479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_341479.main := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  have h3 := hf 3
  norm_num at h1 h3
  rw [h1] at h3
  nlinarith [sq_nonneg (f 1 ^ 2), sq_nonneg (f 1 - 1 / 4), sq_nonneg (f 1)]
