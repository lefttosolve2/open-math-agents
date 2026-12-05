import OMAStatements.S_mse_405234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_405234.main := by
  rintro s ⟨a, b, rfl⟩ n
  induction n with
  | zero => exact ⟨a, b, by ring⟩
  | succ k ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨c + d, c - d, ?_⟩
    calc (2 : ℤ) ^ (k + 1) * (a ^ 2 + b ^ 2) = 2 * (2 ^ k * (a ^ 2 + b ^ 2)) := by ring
      _ = 2 * (c ^ 2 + d ^ 2) := by rw [h]
      _ = (c + d) ^ 2 + (c - d) ^ 2 := by ring
