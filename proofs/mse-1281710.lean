import OMAStatements.S_mse_1281710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1281710.main := by
  intro n m hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 := Int.ediv_mul_le (n + m - 1) hm.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (n + m - 1) hm
  set k := (n + m - 1) / m
  have hf : ⌊((n + m - 1 : ℤ) : ℚ) / m⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ hmq, div_lt_iff₀ hmq]
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  rw [hf, Int.ceil_eq_iff, div_le_iff₀ hmq, lt_div_iff₀ hmq]
  have hz1 : (k - 1) * m < n := by linarith
  have hz2 : n ≤ k * m := by linarith
  constructor
  · exact_mod_cast hz1
  · exact_mod_cast hz2
