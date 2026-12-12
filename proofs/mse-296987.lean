import OMAStatements.S_mse_296987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_296987.main := by
  intro a
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-4, 7, by ring⟩
