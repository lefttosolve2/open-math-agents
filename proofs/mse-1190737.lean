import OMAStatements.S_mse_1190737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1190737.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := Nat.sqrt_le' m
  have h2 := Nat.lt_succ_sqrt' m
  simp only [Nat.succ_eq_add_one] at h2
  refine ⟨Nat.sqrt m + 1, ?_, ?_⟩
  · exact h2
  · have h3 : 2 * Nat.sqrt m ≤ Nat.sqrt m ^ 2 + 1 := by
      zify
      nlinarith [sq_nonneg ((Nat.sqrt m : ℤ) - 1)]
    nlinarith [h1, h3]
