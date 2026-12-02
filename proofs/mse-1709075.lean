import OMAStatements.S_mse_1709075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1709075.main := by
  intro a b c h
  have h1 : IsCoprime a b := ⟨1, -c, by rw [h]; ring⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp h1
