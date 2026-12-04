import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1
import Mathlib

-- Proof of step ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H1`

Proves the sufficient direction of Proth's primality test for `N = 3 * 2 ^ (n + 1) + 1` (`1 ≤ n`):
if `a ^ (3 * 2 ^ n) = -1` in `ZMod N`, then for any prime divisor `p` of `N` the projection `b`
of `a` to `ZMod p` satisfies `b ^ (3 * 2 ^ n) = -1 ≠ 1` and `b ^ (3 * 2 ^ (n + 1)) = 1`.
Hence `2 ^ (n + 1) ∣ orderOf b ∣ p - 1`, giving `2 ^ (n + 1) < p`. If `N` were composite, its
least prime factor `p = N.minFac` would satisfy `(2 ^ (n + 1)) ^ 2 < p ^ 2 ≤ N = 3 * 2 ^ (n + 1) + 1`,
contradicting `4 ≤ 2 ^ (n + 1)`.
-/

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n a hn ha
  let N : ℕ := 3 * 2 ^ (n + 1) + 1
  have hpow_ge : 4 ≤ 2 ^ (n + 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN_pos : 0 < N := by dsimp only [N]; omega
  have hN_ne1 : N ≠ 1 := by dsimp only [N]; omega
  by_contra hN_not_prime
  set p : ℕ := N.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hN_ne1
  have hp_dvd : p ∣ 3 * 2 ^ (n + 1) + 1 := Nat.minFac_dvd N
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self hN_pos hN_not_prime
  have hp_ne_two : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero n)
    obtain ⟨q, hq⟩ := hp_dvd
    omega
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne_two.symm
  have : Fact p.Prime := ⟨hp_prime⟩
  have : Fact (2 < p) := ⟨hp_gt2⟩
  let b : ZMod p := ZMod.castHom hp_dvd (ZMod p) a
  have hb_half : b ^ (3 * 2 ^ n) = -1 := by
    change (ZMod.castHom hp_dvd (ZMod p) a) ^ (3 * 2 ^ n) = -1
    rw [← map_pow, ha, map_neg, map_one]
  have hb_full : b ^ (3 * 2 ^ (n + 1)) = 1 := by
    have hexp : 3 * 2 ^ (n + 1) = (3 * 2 ^ n) * 2 := by
      rw [pow_succ]
      ring
    rw [hexp, pow_mul, hb_half]
    norm_num
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    have h0 : b ^ (3 * 2 ^ (n + 1)) = 0 := by
      rw [hb0, zero_pow (by positivity)]
    rw [hb_full] at h0
    exact one_ne_zero h0
  have hb_half_ne_one : b ^ (3 * 2 ^ n) ≠ 1 := by
    rw [hb_half]
    exact ZMod.neg_one_ne_one
  have hd_dvd_full : orderOf b ∣ 3 * 2 ^ (n + 1) := orderOf_dvd_iff_pow_eq_one.mpr hb_full
  have hd_not_dvd_half : ¬ orderOf b ∣ 3 * 2 ^ n := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hb_half_ne_one
  have hpow_dvd_ord : 2 ^ (n + 1) ∣ orderOf b := by
    by_cases h3 : 3 ∣ orderOf b
    · obtain ⟨m, hm⟩ := h3
      have hm_dvd : m ∣ 2 ^ (n + 1) := by
        rw [hm] at hd_dvd_full
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp hd_dvd_full
      obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
      have hk_eq : k = n + 1 := by
        by_contra hne
        have hk_le_n : k ≤ n := by omega
        exact hd_not_dvd_half (hm ▸ mul_dvd_mul_left 3 (pow_dvd_pow 2 hk_le_n))
      rw [hm, hk_eq]
      exact dvd_mul_left _ _
    · have hcop : Nat.Coprime (orderOf b) 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
      have hd_dvd_pow : orderOf b ∣ 2 ^ (n + 1) := hcop.dvd_of_dvd_mul_left hd_dvd_full
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_pow
      have hk_eq' : k = n + 1 := by
        by_contra hne
        have hk_le_n : k ≤ n := by omega
        exact hd_not_dvd_half (hk_eq ▸ dvd_mul_of_dvd_right (pow_dvd_pow 2 hk_le_n) 3)
      rw [hk_eq, hk_eq']
  have hord_dvd_pm1 : orderOf b ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hb_ne_zero)
  have hpow_dvd_pm1 : 2 ^ (n + 1) ∣ p - 1 := hpow_dvd_ord.trans hord_dvd_pm1
  have hpm1_pos : 0 < p - 1 := by omega
  have hpow_le_pm1 : 2 ^ (n + 1) ≤ p - 1 := Nat.le_of_dvd hpm1_pos hpow_dvd_pm1
  have hpow_lt_p : 2 ^ (n + 1) < p := by omega
  have hsq_lt : (2 ^ (n + 1)) ^ 2 < p ^ 2 := by nlinarith
  dsimp only [N] at hp_sq
  nlinarith
