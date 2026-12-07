import OMAStatements.S_mse_3626667

-- Problem: If $q^k n^2$ is an odd perfect number with special prime $q$, then $k \neq 1$ (MSE version)
-- Upstream: formal-conjectures statements/mse-3626667.lean:0 (declaration OMA.S_mse_3626667.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ]
    ring
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have h1 : i * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hi
  have h2 : (q + 1) * (q + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 0 < n := by omega
  nlinarith
