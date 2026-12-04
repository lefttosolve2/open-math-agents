import OMAStatements.S_mse_558118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_558118.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hf : (m + 2 + 1).factorial = ((m + 3) * (m + 2) * (m + 1)) * m.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hs : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hf, show m + 2 - 2 = m by omega, Nat.mul_div_cancel _ (Nat.factorial_pos m), hs]
  ring
