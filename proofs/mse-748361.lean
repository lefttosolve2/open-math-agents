import OMAStatements.S_mse_748361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_748361.main := by
  intro n hn
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · norm_num
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < n := by linarith
  constructor
  · have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have hlog : 1 ≤ Real.log 3 := by
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hexp : (3 : ℝ) ^ ((1 : ℝ) / n) = Real.exp (Real.log 3 / n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    rw [hexp]
    have h1 := Real.add_one_le_exp (Real.log 3 / n)
    have key : 2 / (3 * (n : ℝ) - 2) ≤ Real.log 3 / n := by
      rw [div_le_div_iff₀ (by linarith) hnpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (by linarith : (0 : ℝ) ≤ 3 * n - 2)]
    linarith
  · have hb : (3 : ℝ) ≤ (1 + 2 / (n : ℝ)) ^ n := by
      have h0 : (0 : ℝ) ≤ 2 / n := by positivity
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 2 / n) n
      have e : (n : ℝ) * (2 / n) = 2 := by field_simp
      rw [e] at this
      linarith
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3) hb (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega), ← one_div] at this
    exact this
