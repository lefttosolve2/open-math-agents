import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H3: hypothesis H3 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2
-- Credit: @zepedroc
-- H3 := ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m → 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) → ∀ s : ℕ, m = s ^ 2 → 2 ^ (a + 1) < s

/-!
# The square root of the odd part exceeds `2 ^ (a + 1)`

J. R. M. Antalan, J. A. B. Dris, *Some New Results On Even Almost Perfect Numbers Which
Are Not Powers Of Two*, arXiv:1602.04248.

Write `N = 2 ^ (a + 1)`; the hypothesis is equivalent to `(N - 1) * (σ(m) - m) = m - 1`
(`key_reformulation_aux` of the reduction). Let `m = s ^ 2`. Then `s > 1`, so `1`, `s` and
`m` are three distinct divisors of `m` and `σ(m) - m ≥ s + 1`. Hence
`(N - 1) * (s + 1) ≤ s ^ 2 - 1 = (s - 1) * (s + 1)`, so `N ≤ s`. Equality is impossible:
`N` is even, while `s` is odd because `m` is. The proof substitutes `s = t + 2` to stay in
the natural numbers.
-/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H3 := by
  intro a m ha hm hm1 heq s hms
  have hm0 : 0 < m := by omega
  have hkey : (2 ^ (a + 1) - 1) * (σ 1 m - m) = m - 1 :=
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.key_reformulation_aux
      hm0 heq
  -- `s ≥ 2`, because `m = s ^ 2 > 1`
  have hs1 : 1 < s := by
    by_contra h
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl <;> simp at hms <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have hsm : t + 2 < m := by rw [hms]; nlinarith
  -- `1`, `s` and `m` are three distinct divisors of `m`
  have hsig : 1 + (t + 2) + m ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hsub : ({1, t + 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0.ne'⟩
      rcases hd with h | h | h
      · rw [h]; exact one_dvd _
      · rw [h, hms]; exact dvd_pow_self _ two_ne_zero
      · rw [h]
    have hsum : ∑ d ∈ ({1, t + 2, m} : Finset ℕ), d = 1 + (t + 2) + m := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc 1 + (t + 2) + m = ∑ d ∈ ({1, t + 2, m} : Finset ℕ), d := hsum.symm
      _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub
  -- `(N - 1) * (s + 1) ≤ m - 1 = (s - 1) * (s + 1)`
  have hm1' : m - 1 = (t + 1) * (t + 3) := by
    have h : m = (t + 1) * (t + 3) + 1 := by rw [hms]; ring
    omega
  have h1 : (2 ^ (a + 1) - 1) * (t + 3) ≤ (t + 1) * (t + 3) := by
    calc (2 ^ (a + 1) - 1) * (t + 3) ≤ (2 ^ (a + 1) - 1) * (σ 1 m - m) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = m - 1 := hkey
      _ = (t + 1) * (t + 3) := hm1'
  have h2 : 2 ^ (a + 1) - 1 ≤ t + 1 := Nat.le_of_mul_le_mul_right h1 (by omega)
  have hle : 2 ^ (a + 1) ≤ t + 2 := by omega
  -- equality is excluded by parity: `2 ^ (a + 1)` is even, `s` is odd
  rcases Nat.lt_or_ge (2 ^ (a + 1)) (t + 2) with h | h
  · exact h
  · exfalso
    have hse : t + 2 = 2 ^ (a + 1) := le_antisymm h hle
    have hev : Even m := by
      rw [hms, hse]
      exact Nat.even_pow.mpr ⟨Nat.even_pow.mpr ⟨even_two, by omega⟩, two_ne_zero⟩
    exact (Nat.not_even_iff_odd.mpr hm) hev
