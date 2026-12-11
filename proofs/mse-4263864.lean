import OMAStatements.S_mse_4263864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263864.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : 2 ^ (2 ^ (k + 1)) = 4 ^ (2 ^ k) := by
    rw [pow_succ, pow_mul']
    norm_num
  have h4 : 4 ^ (2 ^ k) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [e]
  omega
