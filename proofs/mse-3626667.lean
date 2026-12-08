import OMAStatements.S_mse_3626667

open OMA.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst k
  have hsigma : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [pow_one, ArithmeticFunction.sigma_apply, hq.divisors]
    simp [Nat.add_comm, hq.ne_one, hq.one_lt.ne]
  rw [hsigma] at hprod hdiv
  have hile : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have hbound : 2 * n ^ 2 ≤ (q + 1) * (q + 1) := by
    calc
      2 * n ^ 2 = i * (q + 1) := hprod.symm
      _ ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) hile
  have hge : q + 1 ≤ n := by omega
  have hsq : (q + 1) * (q + 1) ≤ n * n := Nat.mul_le_mul hge hge
  nlinarith [sq_nonneg n, sq_nonneg q]
