import OMAStatements.S_mse_3422132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3422132.main := by
  have aux : ∀ k : ℕ, 2 ^ (4 ^ (k + 1)) % 21 = 16 := by
    intro k
    induction k with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ 4 (j + 1), pow_mul, Nat.pow_mod, ih]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := aux k
  omega
