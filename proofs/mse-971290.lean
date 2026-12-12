import OMAStatements.S_mse_971290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_971290.main := by
  intro n h2 h3
  have h : n ^ 2 % 12 = 1 := by
    have : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Nat.mul_mod, h]
  generalize n ^ 2 = m at h ⊢
  exact ⟨m / 12, by omega⟩
