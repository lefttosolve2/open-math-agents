import OMAStatements.S_mse_1139896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1139896.main := by
  intro a
  exact ⟨Polynomial.X ^ 2 + 2 * Polynomial.X + (3 - Polynomial.C a), by ring⟩
