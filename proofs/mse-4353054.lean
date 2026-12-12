import OMAStatements.S_mse_4353054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4353054.main := by
  have h : ∀ m : ℕ, ((m : ℚ) + 1) + ∑ k ∈ Finset.Icc 1 m, harmonic k = ((m : ℚ) + 1) * harmonic (m + 1) := by
    intro m
    induction m with
    | zero => simp [harmonic_succ, harmonic_zero]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), harmonic_succ (k + 1)]
      push_cast
      have hinv : ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1 + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      linear_combination ih - hinv
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  push_cast
  exact h m
