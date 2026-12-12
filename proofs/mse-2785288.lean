import OMAStatements.S_mse_2785288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2785288.main := by
  have hb : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n - (2 + 1 / (n : ℝ)) ^ n ≤ -((2 : ℝ) ^ n / 2) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hnn : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
    have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (2 * n) by linarith) n
    have heq : (2 + 1 / (n : ℝ)) ^ n = 2 ^ n * (1 + 1 / (2 * n)) ^ n := by
      rw [← mul_pow]
      congr 1
      first | (field_simp; ring) | field_simp
    have hmul : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by
      first | (field_simp; ring) | field_simp
    rw [hmul] at hber
    rw [heq]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hber h2.le]
  have ht : Filter.Tendsto (fun n : ℕ => -((2 : ℝ) ^ n / 2)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_neg_atTop_atBot.comp
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rw [Filter.tendsto_atBot]
  intro b
  filter_upwards [ht.eventually (Filter.eventually_le_atBot b), Filter.eventually_ge_atTop 1] with n h1 h2
  exact le_trans (hb n h2) h1
