import OMAStatements.S_mse_174543
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_174543.main := by
  intro n
  have hc : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    have h2 := (Int.mod_modEq n 3).symm.pow 2
    unfold Int.ModEq at h2
    rw [h2]
    have h0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
    have h1 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
    generalize n % 3 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  generalize n ^ 2 = X at hc ⊢
  refine ⟨?_, ?_⟩
  · rcases hc with h | h
    · exact ⟨X / 3, Or.inl (by omega)⟩
    · exact ⟨X / 3, Or.inr (by omega)⟩
  · rintro ⟨k, hk⟩
    omega
