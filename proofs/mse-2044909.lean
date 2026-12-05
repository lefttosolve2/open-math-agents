import OMAStatements.S_mse_2044909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2044909.main := by
  intro a b h
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  have h1 : IsCoprime a (a + b) := by
    rw [add_comm]
    simpa using h.add_mul_left_right 1
  have h2 : IsCoprime b (a + b) := by
    simpa using h.symm.add_mul_left_right 1
  exact h1.pow_left.mul_left h2.pow_left
