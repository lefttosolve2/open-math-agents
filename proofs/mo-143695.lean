import OMAStatements.S_mo_143695

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_143695.main := by
  intro p prime
  rw [← pow_mul]
  change 2 * ((p ^ 4 : ℕ) : ℤ) - ∑ d ∈ (p ^ 4).divisors, (d : ℤ) =
    (p : ℤ)^4 - p^3 - p^2 - p - 1
  rw [Nat.sum_divisors_prime_pow prime]
  simp only [Nat.cast_pow]
  norm_num [Finset.sum_range_succ]
  ring
