import OMAStatements.S_mse_311329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311329.main := by
  intro n k hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k) := Nat.choose_le_pow_div k n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) ^ k / (Nat.factorial k) ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
  have hfac : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk0 k
  rw [div_le_iff₀ hfac] at h2
  have he : Real.exp 1 ^ k = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, mul_pow, he]
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k) := h1
    _ ≤ Real.exp k * (n : ℝ) ^ k / (k : ℝ) ^ k := by
      rw [div_le_div_iff₀ hfac hkk]
      nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k)]
