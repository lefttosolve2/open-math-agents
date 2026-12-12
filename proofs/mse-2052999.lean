import OMAStatements.S_mse_2052999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2052999.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by linear_combination h5 / 4
  rw [Nat.add_sub_cancel]
  linear_combination (-((1 + Real.sqrt 5) / 2) ^ m) * hφ
