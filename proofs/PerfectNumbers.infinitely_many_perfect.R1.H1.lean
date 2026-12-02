import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1
import Mathlib

/-! Euclid: `2^k (2^(k+1) - 1)` is perfect when `2^(k+1) - 1` is prime. The two lemmas below are
taken from the Mathlib Archive file Archive/Wiedijk100Theorems/PerfectNumbers.lean (Apache 2.0,
authors Aaron Anderson), which is not part of the Mathlib library itself. -/

namespace PerfectR1H1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

end PerfectR1H1

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R1.H1 := by
  intro k hk
  exact PerfectR1H1.perfect_two_pow_mul_mersenne_of_prime k hk
