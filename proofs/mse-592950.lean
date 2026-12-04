import OMAStatements.S_mse_592950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_592950.main := by
  intro m n _ _ h
  have hc : Nat.Coprime (Nat.fib n) (Nat.fib m) := by
    show Nat.gcd (Nat.fib n) (Nat.fib m) = 1
    rw [← Nat.fib_gcd, Nat.Coprime.gcd_eq_one h.symm, Nat.fib_one]
  exact hc.mul_dvd_of_dvd_of_dvd (Nat.fib_dvd n (m * n) (dvd_mul_left n m)) (Nat.fib_dvd m (m * n) (dvd_mul_right m n))
