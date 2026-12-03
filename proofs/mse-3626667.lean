import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv
  rintro rfl
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq] at hprod hdiv
  simp [Finset.sum_range_succ] at hprod hdiv
  have hi : i ≤ 1 + q := Nat.le_of_dvd (by omega) hdiv
  nlinarith
