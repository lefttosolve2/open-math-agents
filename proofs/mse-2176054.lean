import OMAStatements.S_mse_2176054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2176054.main := by
  intro n θ x
  have h : x ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul]
  rw [← map_pow, h, map_one]
