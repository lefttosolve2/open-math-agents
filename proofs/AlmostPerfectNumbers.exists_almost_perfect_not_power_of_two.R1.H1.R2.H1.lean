import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H1: hypothesis H1 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2
-- Credit: @zepedroc
-- H1 := ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m → 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) → ¬ 3 ∣ m

/-!
# An even almost perfect number that is not a power of two is not divisible by 3

R. M. Antalan, *Why even almost perfect number should not be divisible by 3?*,
AIP Conf. Proc. 1602 (2014) 881-885.

Write `N = 2 ^ (a + 1)`, so `N ≥ 4`, and the hypothesis reads `1 + (N - 1) * σ(m) = N * m`.
Suppose `m = 3 * k`.

* If `k = 1`, the divisors `1` and `3` give `σ(m) ≥ 4`, hence `4 * (N - 1) ≤ 3 * N - 1`,
  that is `N ≤ 3`.
* If `k > 1`, then `1`, `k` and `3 * k` are three distinct divisors, so `σ(m) ≥ 4 * k + 1`,
  hence `(N - 1) * (4 * k + 1) ≤ 3 * N * k - 1`, that is `N * k + N ≤ 4 * k`.

Both contradict `N ≥ 4`. The proof substitutes `N = n + 4` to stay in the natural numbers.
-/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H1 := by
  intro a m ha hm hm1 heq h3
  obtain ⟨k, rfl⟩ := h3
  have hk0 : 0 < k := by omega
  have hm0 : 0 < 3 * k := by omega
  -- write `2 ^ (a + 1) = n + 4`
  have hN4 : 4 ≤ 2 ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ (a + 1) = n + 4 := ⟨2 ^ (a + 1) - 4, by omega⟩
  have h2 : 2 * (2 ^ a * (3 * k)) = 2 ^ (a + 1) * (3 * k) := by rw [pow_succ]; ring
  rw [h2, hn] at heq
  have e : n + 4 - 1 = n + 3 := by omega
  rw [e] at heq
  -- now `heq : 1 + (n + 3) * σ 1 (3 * k) = (n + 4) * (3 * k)`
  by_cases hk1 : k = 1
  · -- `m = 3`: the divisors `1` and `3` already give `σ 1 3 ≥ 4`
    subst hk1
    have hsig : 4 ≤ σ 1 (3 * 1) := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hsub : ({1, 3} : Finset ℕ) ⊆ (3 * 1).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        rcases hd with h | h <;> rw [h] <;> norm_num
      have h := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
      rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at h
      omega
    nlinarith [Nat.mul_le_mul_left (n + 3) hsig]
  · -- `m = 3 * k` with `k > 1`: `1`, `k` and `3 * k` are three distinct divisors
    have hsig : 1 + k + 3 * k ≤ σ 1 (3 * k) := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hsub : ({1, k, 3 * k} : Finset ℕ) ⊆ (3 * k).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, hm0.ne'⟩
        rcases hd with h | h | h
        · rw [h]; exact one_dvd _
        · rw [h]; exact Dvd.intro_left 3 rfl
        · rw [h]
      have hsum : ∑ d ∈ ({1, k, 3 * k} : Finset ℕ), d = 1 + k + 3 * k := by
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp only [Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc 1 + k + 3 * k = ∑ d ∈ ({1, k, 3 * k} : Finset ℕ), d := hsum.symm
        _ ≤ ∑ d ∈ (3 * k).divisors, d := Finset.sum_le_sum_of_subset hsub
    nlinarith [Nat.mul_le_mul_left (n + 3) hsig, Nat.zero_le (n * k)]
