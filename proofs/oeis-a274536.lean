import OMAStatements.S_oeis_a274536
import Mathlib
open ArithmeticFunction
-- Write n = 5^e m with 5 ∤ m. Multiplicativity and σ(5^(e+1)) = 5 σ(5^e) + 1 reduce the identity to
-- σ(5^e) = 1, that is 5^e = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a274536.main := by
  intro n hn
  have hp : Nat.Prime 5 := by norm_num
  have s k : sigma 1 (5 ^ (k + 1)) = 5 * sigma 1 (5 ^ k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
      Finset.mul_sum]
    simp [pow_succ, mul_comm]
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 5 (by simp)
  have c j : Nat.Coprime (5 ^ j) m := (hp.coprime_iff_not_dvd.2 hm).pow_left j
  rw [OMA.S_oeis_a274536.a, ← mul_assoc 5, ← pow_succ',
    isMultiplicative_sigma.map_mul_of_coprime (c _),
    isMultiplicative_sigma.map_mul_of_coprime (c _), s, ← mul_assoc,
    Nat.mul_left_inj (sigma_pos 1 m (by rintro rfl; simp at hm)).ne',
    show 6 * sigma 1 (5 ^ e) = 5 * sigma 1 (5 ^ e) + 1 ↔ sigma 1 (5 ^ e) = 1 by omega,
    sigma_eq_one_iff]
  rcases e with _ | j
  · simp [hm]
  · simp [(dvd_pow_self 5 j.succ_ne_zero).mul_right m]
