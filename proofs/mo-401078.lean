import OMAStatements.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hd
  have hdiv := Nat.le_of_dvd (by positivity : 0 < n ^ 2 + 1) hd
  have hn2 : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hn 2
  have hprod : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
  nlinarith