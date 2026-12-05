import OMAStatements.S_oeis_a272027
import Mathlib
open ArithmeticFunction
-- Write n = p^e m with p ∤ m. Multiplicativity and σ(p^(e+1)) = p σ(p^e) + 1 reduce the identity to
-- σ(p^e) = 1, that is p^e = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a272027.main := by
  have key (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
      (p + 1) * sigma 1 n = sigma 1 (p * n) ↔ ¬ p ∣ n := by
    have s k : sigma 1 (p ^ (k + 1)) = p * sigma 1 (p ^ k) + 1 := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
        Finset.mul_sum]
      simp [pow_succ, mul_comm]
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
    have c j : Nat.Coprime (p ^ j) m := (hp.coprime_iff_not_dvd.2 hm).pow_left j
    rw [← mul_assoc p, ← pow_succ', isMultiplicative_sigma.map_mul_of_coprime (c _),
      isMultiplicative_sigma.map_mul_of_coprime (c _), s, ← mul_assoc,
      Nat.mul_left_inj (sigma_pos 1 m (by rintro rfl; simp at hm)).ne', add_one_mul,
      show p * sigma 1 (p ^ e) + sigma 1 (p ^ e) = p * sigma 1 (p ^ e) + 1 ↔
        sigma 1 (p ^ e) = 1 by omega, sigma_eq_one_iff]
    rcases e with _ | j
    · simp [hm]
    · simp [(dvd_pow_self p j.succ_ne_zero).mul_right m, hp.ne_one]
  refine ⟨fun n hn => ?_, key⟩
  rw [OMA.S_oeis_a272027.a, Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  exact key 2 Nat.prime_two n hn
