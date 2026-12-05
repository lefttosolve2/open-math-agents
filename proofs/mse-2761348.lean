import OMAStatements.S_mse_2761348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2761348.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp : (3 + Real.sqrt 5) ^ 2 = 6 * (3 + Real.sqrt 5) - 4 := by linear_combination h5
  have hq : (3 - Real.sqrt 5) ^ 2 = 6 * (3 - Real.sqrt 5) - 4 := by linear_combination h5
  linear_combination (3 + Real.sqrt 5) ^ m * hp + (3 - Real.sqrt 5) ^ m * hq
