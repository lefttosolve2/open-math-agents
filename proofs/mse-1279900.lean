import OMAStatements.S_mse_1279900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1279900.main := by
  intro a b x y h
  have h1 : IsCoprime a b := ⟨x, y, by linarith⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp h1
