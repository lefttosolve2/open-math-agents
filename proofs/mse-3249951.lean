import OMAStatements.S_mse_3249951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3249951.main := by
  intro n hn
  have h : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    rw [show (3 * q + 1) ^ 2 = 1 + 3 * (3 * q ^ 2 + 2 * q) by ring, Int.add_mul_emod_self_left] <;> norm_num
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    rw [show (3 * q + 2) ^ 2 = 1 + 3 * (3 * q ^ 2 + 4 * q + 1) by ring, Int.add_mul_emod_self_left] <;> norm_num
