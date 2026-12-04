import OMAStatements.S_mse_438169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_438169.main := by
  refine ⟨Nat.doubleFactorial 99, ?_⟩
  have h1 : Nat.factorial 100 = Nat.doubleFactorial 100 * Nat.doubleFactorial 99 := Nat.factorial_eq_mul_doubleFactorial 99
  have h2 : Nat.doubleFactorial 100 = 2 ^ 50 * Nat.factorial 50 := Nat.doubleFactorial_two_mul 50
  rw [h1, h2]
  ring
