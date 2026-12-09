import OMAStatements.S_mse_2594928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2594928.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [le_div_iff₀ hkk] at ih
    have hb : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        have := Real.add_one_le_exp (1 / (k : ℝ))
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 k
      rw [← Real.exp_nat_mul, show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp] at h2
      have e2 : (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k = ((k : ℝ) + 1) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [← e2]
      exact mul_le_mul_of_nonneg_right h2 hkk.le
    have e1 : ((Nat.factorial (k + 1) : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ (k + 1) = (Nat.factorial k : ℝ) / ((k : ℝ) + 1) ^ k := by
      rw [Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      field_simp
    have e3 : Real.exp (1 - ((k + 1 : ℕ) : ℝ)) = Real.exp (1 - k) / Real.exp 1 := by
      rw [← Real.exp_sub]
      push_cast
      ring_nf
    rw [e1, e3, div_le_div_iff₀ (Real.exp_pos 1) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (1 - (k : ℝ))).le, Real.exp_pos 1]
