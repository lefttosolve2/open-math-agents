import OMAStatements.S_mse_3838814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3838814.main := by
  intro n
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-4 * n, 2 * n ^ 2 - 1, by ring⟩
