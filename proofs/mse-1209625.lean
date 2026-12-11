import OMAStatements.S_mse_1209625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1209625.main := by
  intro x
  have hc : x ^ 5 % 11 = 0 ∨ x ^ 5 % 11 = 1 ∨ x ^ 5 % 11 = 10 := by
    have h2 := (Int.mod_modEq x 11).symm.pow 5
    unfold Int.ModEq at h2
    rw [h2]
    have h0 : 0 ≤ x % 11 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 11 < 11 := Int.emod_lt_of_pos x (by norm_num)
    generalize x % 11 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  generalize x ^ 5 = X at hc ⊢
  rcases hc with h | h | h
  · exact ⟨X / 11, Or.inl (by omega)⟩
  · exact ⟨X / 11, Or.inr (Or.inl (by omega))⟩
  · exact ⟨X / 11 + 1, Or.inr (Or.inr (by omega))⟩
