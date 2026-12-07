import OMAStatements.S_mo_431427
import Mathlib

open Polynomial in
theorem dh431427 (k : ℕ) : derivative (hermite (k + 1)) = ((k : ℤ[X]) + 1) * hermite k := by
  induction k with
  | zero => simp [hermite_one, hermite_zero]
  | succ k ih =>
    rw [hermite_succ (k + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, hermite_succ k]
    have h1 : derivative ((k : ℤ[X]) + 1) = 0 := by
      rw [derivative_add, derivative_natCast, derivative_one, add_zero]
    rw [h1, zero_mul, zero_add]
    push_cast
    ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_431427.main := by
  intro n
  rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, dh431427 n,
    derivative_mul]
  have h1 : derivative ((n : ℤ[X]) + 1) = 0 := by
    rw [derivative_add, derivative_natCast, derivative_one, add_zero]
  rw [h1, zero_mul, zero_add, nsmul_eq_mul]
  push_cast
  ring
