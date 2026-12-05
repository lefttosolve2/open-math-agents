import OMAStatements.S_mse_2392550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2392550.main := by
  intro a b h
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  have h1 : IsCoprime a (b ^ 2 + a * a) := (IsCoprime.pow_right h).add_mul_left_right a
  have h2 : IsCoprime b (a ^ 2 + b * b) := (IsCoprime.pow_right h.symm).add_mul_left_right b
  have h1' : IsCoprime a (a ^ 2 + b ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = b ^ 2 + a * a by ring]
    exact h1
  have h2' : IsCoprime b (a ^ 2 + b ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = a ^ 2 + b * b by ring]
    exact h2
  exact h1'.mul_left h2'
