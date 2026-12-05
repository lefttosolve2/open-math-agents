import OMAStatements.S_mse_144176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_144176.main := by
  intro n hn
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  constructor
  · induction n, hn using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      rw [Nat.factorial_succ]
      push_cast
      have hk0 : (0 : ℝ) < k := by
        have : (6 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have bern : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
        have h0 : (0 : ℝ) ≤ 1 / k := by positivity
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / k) k
        rw [mul_one_div_cancel hk0.ne'] at this
        linarith
      have e : (((k : ℝ) + 1) / 2) ^ k = ((k : ℝ) / 2) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        congr 1
        first | (field_simp; ring) | field_simp
      have hp : 0 < ((k : ℝ) / 2) ^ k := by positivity
      have hq : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
      rw [pow_succ, e]
      have A := mul_lt_mul_of_pos_left ih (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bern hp.le) hq
      nlinarith [A, B]
  · have h1 : 1 ≤ n := by omega
    clear hn
    induction n, h1 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Nat.factorial_succ]
      push_cast
      have hk0 : (0 : ℝ) < k := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have e3 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hk0.ne']
      have e : (((k : ℝ) + 1) / 3) ^ k = ((k : ℝ) / 3) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        congr 1
        first | (field_simp; ring) | field_simp
      have hp : 0 < ((k : ℝ) / 3) ^ k := by positivity
      have hq : (0 : ℝ) < ((k : ℝ) + 1) / 3 := by positivity
      rw [pow_succ, e]
      have A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hp.le) hq.le
      have B := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he hp) hq
      have C := mul_lt_mul_of_pos_left ih (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      nlinarith [A, B, C]
