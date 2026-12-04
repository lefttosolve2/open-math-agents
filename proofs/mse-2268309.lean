import OMAStatements.S_mse_2268309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2268309.main := by
  intro k hk
  have h0 : 0 ≤ k ^ 2 - 1 := by nlinarith
  have h1 : k ^ 2 - 1 ≤ k ^ 2 := by linarith
  calc (k ^ 2 - 1) ^ 4 ≤ (k ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = k ^ 8 := by ring
