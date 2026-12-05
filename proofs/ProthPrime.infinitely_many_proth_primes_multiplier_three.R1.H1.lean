import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1
import Mathlib.Tactic

/-! Proth test for multiplier three: a prime factor p of N with p squared at most N
receives an element of order 2 ^ (n + 1), forcing p > 2 ^ (n + 1), a contradiction.
Argument adapted from OMA.solution in proofs/ProthPrime.proth_primality_criterion.lean. -/

-- Step ID: hypothesis H1 of reduction ProthPrime.infinitely_many_proth_primes_multiplier_three.R1
-- Credit: @ehsanmok
theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro m a hm ha
  have hx : 4 ≤ 2 ^ (m + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize hN : 3 * 2 ^ (m + 1) + 1 = N at a ha
  by_contra hnp
  have hq := Nat.minFac_prime (by omega : N ≠ 1)
  have hqd := Nat.minFac_dvd N
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have := Fact.mk hq
  have : Fact (2 < N.minFac) := ⟨lt_of_le_of_ne hq.two_le fun h => by
    obtain ⟨c, hc⟩ := hqd
    rw [← h] at hc
    have h2 : 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) := by ring
    omega⟩
  let c := ZMod.castHom hqd (ZMod N.minFac) a ^ 3
  have hc1 : c ^ 2 ^ m = -1 := by
    rw [show c = ZMod.castHom hqd (ZMod N.minFac) a ^ 3 from rfl,
      ← pow_mul, ← map_pow, ha, map_neg, map_one]
  have hord : orderOf c = 2 ^ (m + 1) :=
    orderOf_eq_prime_pow (by rw [hc1]; exact ZMod.neg_one_ne_one)
      (by rw [pow_succ, pow_mul, hc1]; norm_num)
  have hc0 : c ≠ 0 := fun h => by simp [h, zero_pow (by positivity : 2 ^ m ≠ 0)] at hc1
  have hle : 2 ^ (m + 1) + 1 ≤ N.minFac := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega)
      (hord ▸ ZMod.orderOf_dvd_card_sub_one hc0)
    omega
  nlinarith
