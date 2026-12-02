import OMAStatements.S_mo_401078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have h1 := Nat.le_of_dvd (by positivity) hd
  have h2 : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul hp hq
  have h3 : n * n ≤ x * x := Nat.mul_le_mul hn hn
  nlinarith
