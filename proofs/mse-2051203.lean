import OMAStatements.S_mse_2051203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2051203.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have := Real.exp_one_gt_d9
    norm_num
    linarith
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_lt_iff₀ hf] at ih
    rw [div_lt_iff₀ (by exact_mod_cast Nat.factorial_pos (k + 1)), Nat.factorial_succ]
    push_cast
    have hb : ((k : ℝ) + 1 + 1) ^ (k + 1) < Real.exp 1 * ((k : ℝ) + 1) ^ (k + 1) := by
      have h1 : 1 + 1 / ((k : ℝ) + 1) < Real.exp (1 / ((k : ℝ) + 1)) := by
        have := Real.add_one_lt_exp (show 1 / ((k : ℝ) + 1) ≠ 0 by positivity)
        linarith
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (show k + 1 ≠ 0 by omega)
      rw [← Real.exp_nat_mul] at h2
      have e1 : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by push_cast; field_simp
      have e2 : (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1 + 1) ^ (k + 1) := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [e1] at h2
      rw [← e2]
      exact mul_lt_mul_of_pos_right h2 (by positivity)
    have he : Real.exp ((k : ℝ) + 1) = Real.exp k * Real.exp 1 := Real.exp_add _ _
    rw [he]
    have hE := Real.exp_pos 1
    have : ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
    rw [this] at hb
    nlinarith [mul_lt_mul_of_pos_left ih (mul_pos hE hk0)]
