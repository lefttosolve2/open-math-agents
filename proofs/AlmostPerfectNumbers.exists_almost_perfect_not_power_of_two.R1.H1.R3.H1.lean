import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3.H1: hypothesis H1 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3
-- Credit: @shayan621993
-- Reduce mod p: sigma(p^e) = 1 + p*s, so the equation becomes T + (T - 1)*p*s = T*p^e with
-- T = 2^(a+1). Hence p divides T, so p = 2, contradicting that p^e is odd.

open scoped ArithmeticFunction.sigma

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.H1 := by
  intro a p e _ hp hodd he h
  obtain ⟨s, hs⟩ : ∃ s, σ 1 (p ^ e) = 1 + p * s := by
    refine ⟨∑ k ∈ Finset.range e, p ^ k, ?_⟩
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero,
      Finset.mul_sum, add_comm]
    simp [pow_succ, mul_comm]
  have hT : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have key : 2 ^ (a + 1) + (2 ^ (a + 1) - 1) * (p * s) = 2 ^ (a + 1) * p ^ e := by
    rw [hs] at h
    have : 2 * (2 ^ a * p ^ e) = 2 ^ (a + 1) * p ^ e := by ring
    rw [this] at h
    have e1 : (2 ^ (a + 1) - 1) * (1 + p * s) = (2 ^ (a + 1) - 1) + (2 ^ (a + 1) - 1) * (p * s) := by ring
    omega
  have h1 : p ∣ 2 ^ (a + 1) * p ^ e := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) _
  have h2 : p ∣ (2 ^ (a + 1) - 1) * (p * s) := Dvd.dvd.mul_left (dvd_mul_right p s) _
  rw [← key] at h1
  have h3 : p ∣ 2 ^ (a + 1) := (Nat.dvd_add_left h2).mp h1
  have h4 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h3)
  subst h4
  have hev : Even (2 ^ e) := Nat.even_pow.2 ⟨even_two, by omega⟩
  exact (Nat.not_even_iff_odd.2 hodd) hev
