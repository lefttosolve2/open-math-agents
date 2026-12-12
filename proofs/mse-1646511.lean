import OMAStatements.S_mse_1646511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1646511.main := by
  intro n
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-1, 1, by ring⟩
