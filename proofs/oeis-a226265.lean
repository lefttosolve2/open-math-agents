import OMAStatements.S_oeis_a226265

open OMA.S_oeis_a226265

private theorem factor_shift (n i : ℕ) : factor (n+1) (i+1) = factor n i := by
  unfold factor
  rw [pow_succ (2 : ℚ) (n+1), pow_succ (2 : ℚ) n, pow_succ (2 : ℚ) i]
  rw [← sub_mul, ← sub_mul]
  exact mul_div_mul_right _ _ (by norm_num)

private theorem gaussian_eq (n : ℕ) : gaussian n = (2 : ℚ)^(n+1)-1 := by
  induction n with
  | zero => norm_num [gaussian]
  | succ n ih =>
    unfold gaussian
    rw [Finset.prod_range_succ']
    simp only [factor_shift]
    change gaussian n * factor (n+1) 0 = (2 : ℚ)^(n+1+1)-1
    rw [ih]
    simp only [factor, pow_zero]
    have hp : (1 : ℚ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
    rw [← mul_div_assoc]
    exact (div_eq_iff (sub_ne_zero.mpr hp.ne')).2 (mul_comm _ _)

theorem OMA.solution : type_of% @OMA.S_oeis_a226265.main := by
  intro n _
  rw [count, gaussian_eq]
  norm_num