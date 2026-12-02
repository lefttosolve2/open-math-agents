import OMAStatements.S_mse_431186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_431186.main := by
  intro n
  have h : IsCoprime (3 * n + 2) (4 * n + 3) := ⟨-4, 3, by ring⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp h
