import OMAStatements.S_mse_1986614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1986614.main := by
  intro x y z h
  have h' : (y : ℤ) ^ 2 = (x : ℤ) * z := by exact_mod_cast h
  have hz : ((x + y + z : ℕ) : ℤ) ∣ ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ℤ) := by
    refine ⟨(x : ℤ) - y + z, ?_⟩
    push_cast
    linear_combination 2 * h'
  exact_mod_cast hz
