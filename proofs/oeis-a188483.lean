import OMAStatements.S_oeis_a188483
import Mathlib

open ArithmeticFunction

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188483.main) := by
  intro h
  refine h 550564 (by norm_num) ⟨101, ?_⟩
  rw [OMA.S_oeis_a188483.sigma, ← sigma_one_apply, show 550564 = 2 ^ 2 * 7 ^ 2 * 53 ^ 2 by rfl,
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num),
    sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]
