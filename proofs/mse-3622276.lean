import OMAStatements.S_mse_3622276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3622276.main := by
  intro a ha
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  have hjj : j ^ j < (j + 1) ^ j := Nat.pow_lt_pow_left (by omega) (by omega)
  have hf := Nat.factorial_le_pow j
  have h1 : (j + 1).factorial < (j + 1) ^ (j + 1) := by
    rw [Nat.factorial_succ, pow_succ]
    calc (j + 1) * j.factorial ≤ (j + 1) * j ^ j := Nat.mul_le_mul_left _ hf
      _ < (j + 1) * (j + 1) ^ j := Nat.mul_lt_mul_of_pos_left hjj (by omega)
      _ = (j + 1) ^ j * (j + 1) := by ring
  have h3 : (j + 1) ^ (j + 1) < (j + 2) ^ (j + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  rw [show j + 2 - 1 = j + 1 by omega]
  omega
