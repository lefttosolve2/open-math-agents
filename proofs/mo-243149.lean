import OMAStatements.S_mo_243149
import Mathlib

open scoped ArithmeticFunction.sigma

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_mo_243149.main := by
  constructor
  · intro s
    change (∑ d ∈ (2 ^ s).divisors, d) = 2 * 2 ^ s - 1
    rw [← ArithmeticFunction.sigma_one_apply (2 ^ s), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
    have h := geom_sum_mul_add (1 : ℕ) (s + 1)
    simp only [one_add_one_eq_two, mul_one] at h
    rw [pow_succ] at h
    omega
  · decide
