import OMAReductions.R_oeis_a020700_R1
import Mathlib

theorem sumMul_a020700 (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).primeFactorsList.sum = m.primeFactorsList.sum + n.primeFactorsList.sum := by
  rw [(Nat.perm_primeFactorsList_mul hm hn).sum_eq, List.sum_append]

theorem OMA.solution : OMA.R_oeis_a020700_R1.H2 := by
  intro a b r s ha hb hr hs h1 h2
  rw [sumMul_a020700 _ _ (Nat.mul_ne_zero (by norm_num) ha.ne_zero) (by omega),
    sumMul_a020700 _ _ (by norm_num) ha.ne_zero,
    sumMul_a020700 _ _ (Nat.mul_ne_zero (by norm_num) hb.ne_zero) (by omega),
    sumMul_a020700 _ _ (by norm_num) hb.ne_zero,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb,
    Nat.primeFactorsList_prime Nat.prime_three, Nat.primeFactorsList_prime Nat.prime_two]
  simp only [List.sum_cons, List.sum_nil]
  omega
