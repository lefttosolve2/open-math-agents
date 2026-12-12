import OMAStatements.S_mse_3963344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3963344.main := by
  intro n _
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self (n : ℤ)
  exact ⟨r + 2 - 2 * n, by linear_combination hr⟩
