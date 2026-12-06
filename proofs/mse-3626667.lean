import OMAStatements.S_mse_3626667
import Mathlib.Tactic

/-!
# Proof for MSE 3626667 (Conditional exclusion of exponent one)

We prove `OMA.S_mse_3626667.main`: if `k = 1`, then `σ₁(q^1) = q + 1`. From `i ∣ q + 1`
and `q < n` we get `i ≤ q + 1 ≤ n`, hence `i * σ₁(q^1) ≤ n^2 < 2 * n^2`, contradicting
`i * σ₁(q^1) = 2 * n^2`.
-/

/-- Proves `OMA.S_mse_3626667.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hsig : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [pow_one, ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors hq,
      Finset.sum_pair hq.ne_one.symm]
    omega
  rw [hsig] at hprod hdiv
  have hi_le : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have hqn1 : q + 1 ≤ n := hqn
  have hn2 : 2 ≤ n := (lt_of_le_of_lt hq.two_le hqn).le
  have hprod_le : i * (q + 1) ≤ n ^ 2 := by
    calc i * (q + 1) ≤ n * n := Nat.mul_le_mul (le_trans hi_le hqn1) hqn1
      _ = n ^ 2 := by ring
  nlinarith
