import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

/-!
# The Proth–Pépin sufficiency test for multiplier three

This file proves hypothesis `H1` of the merged reduction
`ProthPrime.infinitely_many_proth_primes_multiplier_three.R1`:
if `n ≥ 1` and a residue `a` modulo `N = 3 * 2^(n+1) + 1` satisfies
`a^(3*2^n) = -1`, then `N` is prime.

The argument is the classical one behind Proth's criterion, specialised to the odd
multiplier `3`.  Put `q = N.minFac`.  Reducing the hypothesis modulo `q` shows that
the multiplicative order of `a^3` in `ZMod q` is exactly `2^(n+1)`; hence
`2^(n+1)` divides `q - 1`.  Every prime divisor of `N` is therefore at least
`2^(n+1) + 1`.  If `N` were composite then `q^2 ≤ N`, while
`(2^(n+1)+1)^2 > 3*2^(n+1)+1 = N`, a contradiction.

No use is made of the upstream `ProthPrime.proth_primality_criterion` (which is
still a `sorry` upstream): the needed order computation is proved directly here.
-/

namespace OMA.ProthMultiplierThree

/-- **Proth sufficiency for `k = 3`.**  For `n ≥ 1`, a residue whose
`(3*2^n)`-th power is `-1` modulo `3*2^(n+1)+1` certifies primality. -/
theorem prime_of_pow_eq_neg_one (n : ℕ) (a : ZMod (3 * 2 ^ (n + 1) + 1))
    (hn : 1 ≤ n) (ha : a ^ (3 * 2 ^ n) = -1) :
    (3 * 2 ^ (n + 1) + 1).Prime := by
  have hpow : 3 * 2 ^ (n + 1) = 2 * (3 * 2 ^ n) := by ring
  have hpos : 0 < 3 * 2 ^ n := by positivity
  generalize hN : 3 * 2 ^ (n + 1) + 1 = N at a ⊢
  by_contra hnp
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  haveI : Fact N.minFac.Prime := ⟨hq⟩
  haveI : Fact (2 < N.minFac) := ⟨lt_of_le_of_ne hq.two_le fun h => by
    obtain ⟨c, hc⟩ := hqd
    rw [← h] at hc
    omega⟩
  -- Reduce the certificate modulo the smallest prime factor `q` of `N`.
  have ha' : a ^ ((N - 1) / 2) = -1 := by
    rw [show (N - 1) / 2 = 3 * 2 ^ n by omega]
    exact ha
  let c : ZMod N.minFac := ZMod.castHom hqd (ZMod N.minFac) a ^ 3
  have hc : c ^ 2 ^ n = -1 := by
    rw [← pow_mul, ← map_pow, show 3 * 2 ^ n = (N - 1) / 2 by omega,
      ha', map_neg, map_one]
  -- The order of `c` is exactly `2^(n+1)`.
  have ho : orderOf c = 2 ^ (n + 1) := orderOf_eq_prime_pow
    (by rw [hc]; exact ZMod.neg_one_ne_one)
    (by rw [pow_succ, pow_mul, hc]; norm_num)
  -- Hence `2^(n+1) ∣ q - 1`, so `2^(n+1) + 1 ≤ q`.
  have hord : 2 ^ (n + 1) + 1 ≤ N.minFac := by
    apply Nat.add_le_of_le_sub hq.pos
    apply Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one fun h =>
      pow_ne_zero _ two_ne_zero (by rw [← ho, h, orderOf_zero])
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

end OMA.ProthMultiplierThree

theorem OMA.solution :
    OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n a hn ha
  exact OMA.ProthMultiplierThree.prime_of_pow_eq_neg_one n a hn ha