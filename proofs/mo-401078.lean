import OMAStatements.S_mo_401078

open OMA.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hnx hp hq hdiv
  have hle : p * q ≤ n ^ 2 + 1 :=
    Nat.le_of_dvd (by omega) hdiv
  have hsq : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hnx 2
  have hmul : (x + 1) * (x + 1) ≤ p * q :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hq)
  nlinarith
