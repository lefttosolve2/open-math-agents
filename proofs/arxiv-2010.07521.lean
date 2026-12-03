import OMAStatements.S_arxiv_2010_07521
import Mathlib

/-!
Compare coefficients of X^(2(n-k)) in (X - 1)^n * (X + 1)^n = (X^2 - 1)^n over the integers.
The coefficient of X^l in (X - 1)^n is (-1)^(n-l) C(n,l), and (X^2 - 1)^n is the expansion
of (X - 1)^n by 2, so its coefficient at 2(n-k) is (-1)^k C(n,n-k) = (-1)^k C(n,k).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_07521.main := by
  intro n k hk
  have h1 : ((X + C (-1 : ℤ)) ^ n * (X + 1) ^ n).coeff (2 * (n - k)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * (n - k)),
        (-1 : ℤ) ^ (n - p.1) * (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_X_add_C_pow, coeff_X_add_one_pow]
  have h2 : (X + C (-1 : ℤ)) ^ n * (X + 1) ^ n = expand ℤ 2 ((X + C (-1 : ℤ)) ^ n) := by
    rw [← mul_pow, map_pow]
    congr 1
    simp only [map_add, expand_X, expand_C]
    simp only [map_neg, map_one]
    ring
  rw [← h1, h2, coeff_expand_mul' two_pos, coeff_X_add_C_pow, Nat.sub_sub_self hk,
    Nat.choose_symm hk]
