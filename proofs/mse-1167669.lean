import OMAStatements.S_mse_1167669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1167669.main := by
  rintro k ⟨m, hm⟩
  have h1 : (10 ^ (2 * k + 1) + 1) % 3 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  rw [hm] at h1
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [Nat.mul_mod, h] at h1
