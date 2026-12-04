import OMAStatements.S_mo_153154
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : Real.sqrt (n ^ 3) = n * Real.sqrt n := by
    rw [show n ^ 3 = n ^ 2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [hs] at h
  have h1 : n * (n / 2) ≤ n * (C * Real.sqrt n) := by nlinarith
  have h2 : n / 2 ≤ C * Real.sqrt n := le_of_mul_le_mul_left h1 hn
  have hsq := Real.sq_sqrt hn.le
  have h3 : (n / 2) ^ 2 ≤ (C * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith
