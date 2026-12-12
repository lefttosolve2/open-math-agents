import OMAStatements.S_mse_1236897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1236897.main := by
  intro n
  refine Nat.isCoprime_iff_coprime.mp ⟨1 + (n : ℤ) * (2 * (n : ℤ) - 1), -(n : ℤ), ?_⟩
  push_cast
  ring
