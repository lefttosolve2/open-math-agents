import OMAStatements.S_mo_93337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have hsq : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 = (a * d + b * c) ^ 2 := by
    calc (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2
        = (a * d - b * c) ^ 2 + 4 * (a * b) * (c * d) := by rw [← h1]; ring
      _ = (a * d + b * c) ^ 2 := by ring
  nlinarith [sq_nonneg (a * d - b * c), sq_nonneg (a * b)]
