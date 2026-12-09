import OMAStatements.S_mse_1756685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1756685.main := by
  intro n hn
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · norm_num
  have hm : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have key : ((n : ℝ) + 1) ^ (n + 1) * ((n : ℝ) - 1) ^ n ≤ (n : ℝ) ^ (2 * n + 1) := by
    have hu : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hw : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 - 1) := div_pos one_pos hu
    have huw : ((n : ℝ) ^ 2 - 1) * (1 / ((n : ℝ) ^ 2 - 1)) = 1 := mul_one_div_cancel hu.ne'
    have bern : 1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have e1 : ((n : ℝ) ^ 2) ^ n = ((n : ℝ) ^ 2 - 1) ^ n * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n := by
      rw [← mul_pow]
      congr 1
      rw [mul_add, mul_one, huw]
      ring
    have e2 : (n : ℝ) ^ (2 * n + 1) = (n : ℝ) * ((n : ℝ) ^ 2) ^ n := by ring
    have e3 : ((n : ℝ) + 1) ^ (n + 1) * ((n : ℝ) - 1) ^ n = ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) ^ n := by
      have : (n : ℝ) ^ 2 - 1 = ((n : ℝ) + 1) * ((n : ℝ) - 1) := by ring
      rw [this, mul_pow]
      ring
    rw [e2, e3, e1]
    have hun : 0 < ((n : ℝ) ^ 2 - 1) ^ n := pow_pos hu n
    have hk : (n : ℝ) + 1 ≤ (n : ℝ) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n := by
      have m2 : 1 ≤ (n : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) := by
        have : (n : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) = ((n : ℝ) ^ 2 - 1) * (1 / ((n : ℝ) ^ 2 - 1)) + 1 / ((n : ℝ) ^ 2 - 1) := by ring
        rw [this, huw]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left bern (by linarith : (0 : ℝ) ≤ n)]
    nlinarith [mul_le_mul_of_nonneg_left hk hun.le]
  have hcast : ((((n + 1) ^ (n + 1) * (n - 1) ^ n : ℕ)) : ℝ) ≤ ((n ^ (2 * n + 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    exact key
  exact_mod_cast hcast
