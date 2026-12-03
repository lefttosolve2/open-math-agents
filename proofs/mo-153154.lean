import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC hineq
  have hs : Real.sqrt (n ^ 3) = Real.sqrt n * n := by
    rw [show n ^ 3 = n * n ^ 2 by ring, Real.sqrt_mul (le_of_lt hn), Real.sqrt_sq (le_of_lt hn)]
  rw [hs] at hineq
  have h1 : n / 2 ≤ C * Real.sqrt n := by
    apply le_of_mul_le_mul_right _ hn
    nlinarith [hineq]
  have h2 : (n / 2) ^ 2 ≤ (C * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (n / 2) ^ 2 ≤ C ^ 2 * n := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn)] at h2
    exact h2
  apply le_of_mul_le_mul_right _ hn
  nlinarith [h3]
