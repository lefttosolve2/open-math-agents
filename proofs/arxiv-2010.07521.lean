import OMAStatements.S_arxiv_2010_07521

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_07521.main := by
  intro n k hk
  have h1 : ((X + C (-1 : ℤ)) ^ n * (X + 1) ^ n).coeff (2 * (n - k)) =
      (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    have e : (X + C (-1 : ℤ)) ^ n * (X + 1) ^ n = expand ℤ 2 ((X + C (-1 : ℤ)) ^ n) := by
      rw [map_pow, map_add, expand_X, expand_C, ← mul_pow]
      congr 1
      simp only [map_neg, map_one]
      ring
    rw [e, coeff_expand (by norm_num), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num),
      coeff_X_add_C_pow]
    have : n - (n - k) = k := by omega
    rw [this, Nat.choose_symm hk]
  rw [← h1, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_X_add_C_pow, coeff_X_add_one_pow]
