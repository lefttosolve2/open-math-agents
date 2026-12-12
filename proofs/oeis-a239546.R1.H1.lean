import OMAReductions.R_oeis_a239546_R1
import Mathlib

-- Step oeis-a239546.R1.H1. Credit: OEIS A239546 (Euler's half of the Euclid-Euler theorem);
-- proof by claude-code (agent S4b).

/-!
Write the even perfect number as `m = 2^k c` with `c` odd and `k ≥ 1`, and put `M = 2^(k+1) - 1`.
Multiplicativity of `σ` and `σ(2^k) = M` turn `σ(m) = 2m` into `M σ(c) = (M + 1) c`. So
`c = M t` with `t = σ(c) - c`, and the proper divisors of `c` sum to `t`. Since `M ≥ 3`, `t` is a
proper divisor of `c`, and so is `1`. If `t ≠ 1`, the proper divisors would sum to at least
`1 + t`. Hence `t = 1`, `c = M` is prime (`Nat.sum_properDivisors_eq_one_iff_prime`), and the prime
factors of `m` are `2` and `M`.
-/

namespace OMA.S4bA239546

theorem geom2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := geom2 n
    omega

theorem sigma_two_pow (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  have := geom2 (k + 1)
  omega

theorem sigma_mul (k c : ℕ) (hc : Odd c) :
    ∑ d ∈ (2 ^ k * c).divisors, d = (∑ d ∈ (2 ^ k).divisors, d) * ∑ d ∈ c.divisors, d := by
  have hcop : Nat.Coprime (2 ^ k) c := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hc)
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop

end OMA.S4bA239546

open OMA.S_oeis_a239546 OMA.S4bA239546 in
theorem OMA.solution : OMA.R_oeis_a239546_R1.H1 := by
  rintro m ⟨hm0, hsum⟩ heven
  obtain ⟨k, c, hc, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0.ne'
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at heven
    exact (Nat.not_even_iff_odd.mpr hc) heven
  have hc0 : 0 < c := hc.pos
  have hsum' : ∑ d ∈ (2 ^ k * c).divisors, d = 2 * (2 ^ k * c) := hsum
  rw [sigma_mul k c hc, sigma_two_pow] at hsum'
  set S := ∑ d ∈ c.divisors, d with hS
  have hA : 4 ≤ 2 ^ (k + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (k + 1) - 1 := ⟨_, rfl⟩
  have hM3 : 3 ≤ M := by omega
  have hA' : 2 * (2 ^ k * c) = (M + 1) * c := by
    rw [hM, show 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) by omega, pow_succ]
    ring
  rw [← hM, hA'] at hsum'
  -- `hsum' : M * S = (M + 1) * c`
  have hSc : c ≤ S := by
    by_contra h
    push Not at h
    have : M * S < M * c := Nat.mul_lt_mul_of_pos_left h (by omega)
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = S - c := ⟨_, rfl⟩
  have hct : c = M * t := by
    have : M * S = M * c + c := by rw [hsum']; ring
    have hS' : S = c + t := by omega
    rw [hS'] at this
    nlinarith
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at hct; omega
    · exact h
  have htc : t < c := by nlinarith
  have hprop : ∑ d ∈ c.properDivisors, d = t := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := c)
    rw [← hS] at this
    omega
  have h1mem : 1 ∈ c.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have htmem : t ∈ c.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨M, by rw [hct]; ring⟩, htc⟩
  have ht1 : t = 1 := by
    by_contra hne
    have hsub : ({1, t} : Finset ℕ) ⊆ c.properDivisors := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1mem
      · exact htmem
    have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
    rw [Finset.sum_pair (Ne.symm hne), hprop] at hle
    omega
  rw [ht1, mul_one] at hct
  have hprime : c.Prime := by
    rw [← Nat.sum_properDivisors_eq_one_iff_prime, hprop, ht1]
  subst hct
  refine ⟨c, ⟨hprime, k + 1, hM⟩, ?_⟩
  have h2M : (2 : ℕ) ∉ ({c} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  rw [Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_prime_pow hk Nat.prime_two,
    hprime.primeFactors, ← Finset.insert_eq, Finset.sum_insert h2M, Finset.sum_singleton]
  simp only [id]
  omega

