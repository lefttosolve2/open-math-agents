import OMAStatements.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hn hp hq hdvd
  have h1 : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul hp hq
  have h2 : n * n ≤ x * x := Nat.mul_le_mul hn hn
  have h3 : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (by positivity) hdvd
  nlinarith
