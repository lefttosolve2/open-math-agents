import OMAStatements.S_mo_401078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have hprod : (x + 1) * (x + 1) ≤ p * q :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : n * n ≤ x * x := Nat.mul_le_mul hn hn
  have hbound : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (by positivity) hd
  nlinarith
