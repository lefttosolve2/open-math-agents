import OMAStatements.S_mse_2816679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2816679.main := by
  intro a b h
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  have h2 : IsCoprime (a ^ 2) (b ^ 2) := h.pow
  have h3 : IsCoprime (a ^ 2 + b ^ 2) (a ^ 2) := by
    rw [add_comm]
    simpa using h2.symm.add_mul_left_left 1
  have h4 : IsCoprime (a ^ 2 + b ^ 2) (b ^ 2) := by
    simpa using h2.add_mul_left_left 1
  exact h3.mul_right h4
