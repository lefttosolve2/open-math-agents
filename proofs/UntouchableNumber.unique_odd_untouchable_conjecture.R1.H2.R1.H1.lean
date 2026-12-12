import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
import Mathlib.Tactic
-- Step UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction
-- UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- Write m = 2k + 1. For k = 0, 1, 3 use s(2) = 1, s(4) = 3, s(8) = 7; k = 2 gives m = 5. For k >= 4 take distinct
-- primes p < q with p + q = 2k; then sigma(pq) = (p + 1)(q + 1), so s(pq) = p + q + 1 = m.

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.AUntouchH1

theorem sigma_prime (p : ℕ) (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors hp]

theorem sigma_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    σ 1 (p * q) = (p + 1) * (q + 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime p hp, sigma_prime q hq]

end OMA.AUntouchH1

theorem OMA.solution :
    OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1.H1 := by
  intro hG m hodd hU
  obtain ⟨k, rfl⟩ := hodd
  rw [Nat.isUntouchable_iff_sigma] at hU
  by_contra hne
  apply hU
  by_cases hk : 4 ≤ k
  · obtain ⟨p, q, hp, hq, hpq, hs⟩ := hG k hk
    refine ⟨p * q, ?_⟩
    have h := OMA.AUntouchH1.sigma_pq p q hp hq hpq
    have h2 : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
    show σ 1 (p * q) - p * q = 2 * k + 1
    rw [h, h2]
    omega
  · interval_cases k
    · exact ⟨2, by rw [sigma_one_apply]; decide⟩
    · exact ⟨4, by rw [sigma_one_apply]; decide⟩
    · exact absurd rfl hne
    · exact ⟨8, by rw [sigma_one_apply]; decide⟩
