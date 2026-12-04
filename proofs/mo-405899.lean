import OMAStatements.S_mo_405899
import Mathlib

-- Gamma(4) = 3 factorial = 6 and Gamma(1) = 1, so the quotient is 6, not 3.

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h : Complex.Gamma ((3 : ℂ) + 1) = 6 := by
    have := Complex.Gamma_nat_eq_factorial 3
    rw [show ((3 : ℕ) : ℂ) = 3 by norm_num] at this
    rw [this]
    norm_num [Nat.factorial]
  rw [h, Complex.Gamma_one]
  norm_num
