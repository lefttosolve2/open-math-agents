import OMAStatements.S_mse_2928775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2928775.main := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have h := hB (show ((k + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + 4 * ((1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ∈ {z : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ z = (m : ℝ) / n + 4 * n / m} from ⟨k + 1, 1, by omega, by omega, rfl⟩)
  push_cast at h
  have hp : (0 : ℝ) < 4 * 1 / ((k : ℝ) + 1) := by positivity
  linarith
