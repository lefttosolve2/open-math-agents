import OMAStatements.S_mse_3626667

/-!
# mse-3626667: the exponent cannot be `1`

If `k = 1` then `σ(q) = q + 1`, and `i ∣ q + 1` gives `i ≤ q + 1`. Hence
`2n² = i (q + 1) ≤ (q + 1)² ≤ n²` (as `q < n`), which is impossible for `n ≥ 1`.
-/

-- Problem: Math.SE 3626667
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv
  rintro rfl
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hq]
    simp [Finset.sum_range_succ]
    ring
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have h1 : 2 * n ^ 2 ≤ (q + 1) ^ 2 := by
    rw [← hprod, sq]
    exact Nat.mul_le_mul_right _ hi
  have h2 : (q + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn : 0 < n := by omega
  have : 0 < n ^ 2 := by positivity
  omega
