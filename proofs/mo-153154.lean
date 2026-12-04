import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs2 : Real.sqrt (n^3) ^ 2 = n^3 := Real.sq_sqrt (by positivity)
  have hsq : (n^2/2)^2 ≤ C^2 * n^3 := by
    calc (n^2/2)^2 ≤ (C * Real.sqrt (n^3))^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = C^2 * n^3 := by rw [mul_pow, hs2]
  have hn3 : 0 < n^3 := pow_pos hn 3
  have key : n * n^3 ≤ 4*C^2 * n^3 := by nlinarith [hsq]
  exact le_of_mul_le_mul_right key hn3
