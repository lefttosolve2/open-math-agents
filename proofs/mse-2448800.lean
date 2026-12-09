import OMAStatements.S_mse_2448800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2448800.main := by
  rintro n _ ⟨r, hr⟩
  have h10 : 10 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hr3 : r * r % 3 = 0 ∨ r * r % 3 = 1 := by
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h <;>
      simp [Nat.mul_mod, h]
  omega
