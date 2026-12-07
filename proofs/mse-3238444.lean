import OMAStatements.S_mse_3238444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3238444.main := by
  intro n hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have key : ∀ m : ℕ, 8 ≤ m → (m : ℝ) ^ 5 ≤ 4 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (m : ℝ) + 1 ≤ 9 / 8 * m := by linarith
      have h2 : ((m : ℝ) + 1) ^ 5 ≤ (9 / 8 * (m : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      have h3 : (9 / 8 * (m : ℝ)) ^ 5 ≤ 4 * (m : ℝ) ^ 5 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      push_cast
      rw [pow_succ (4 : ℝ) m]
      linarith
  rw [le_div_iff₀ hpos]
  have hsq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    first
      | norm_num
      | (norm_num; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have e : ((n : ℝ) ^ ((3 : ℝ) / 2) * n) ^ 2 = (n : ℝ) ^ 5 := by
    rw [mul_pow, hsq]
    ring
  have e2 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have h4 : ((n : ℝ) ^ ((3 : ℝ) / 2) * n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [e, e2]
    exact key n hn
  have ha : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * n := by positivity
  have hb : 0 ≤ (2 : ℝ) ^ n := by positivity
  first
    | exact le_of_pow_le_pow_left₀ (by norm_num) hb h4
    | nlinarith [h4, ha, hb]
