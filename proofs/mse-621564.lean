import OMAStatements.S_mse_621564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_621564.main := by
  have gen : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : ℝ) ^ ((1 : ℝ) / n) < ((n + 1).factorial : ℝ) ^ ((1 : ℝ) / (n + 1)) := by
    intro n hn
    have hnat : n.factorial ^ (n + 1) < (n + 1).factorial ^ n := by
      rw [Nat.factorial_succ, mul_pow, pow_succ]
      have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      have h2 : n ^ n < (n + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
      have h3 : 0 < n.factorial ^ n := pow_pos (Nat.factorial_pos n) n
      have h4 : n.factorial < (n + 1) ^ n := lt_of_le_of_lt h1 h2
      have h5 := mul_lt_mul_of_pos_left h4 h3
      linarith
    have hx : (0 : ℝ) ≤ n.factorial := by positivity
    have hy : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    have hnR : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hu : ((n.factorial : ℝ) ^ ((1 : ℝ) / n)) ^ (n * (n + 1)) = (n.factorial : ℝ) ^ (n + 1) := by
      rw [← Real.rpow_natCast ((n.factorial : ℝ) ^ ((1 : ℝ) / n)) (n * (n + 1)), ← Real.rpow_mul hx]
      have e : (1 : ℝ) / n * ((n * (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]
      rw [e, Real.rpow_natCast]
    have hv : (((n + 1).factorial : ℝ) ^ ((1 : ℝ) / (n + 1))) ^ (n * (n + 1)) =
        ((n + 1).factorial : ℝ) ^ n := by
      rw [← Real.rpow_natCast (((n + 1).factorial : ℝ) ^ ((1 : ℝ) / (n + 1))) (n * (n + 1)),
        ← Real.rpow_mul hy]
      have e : (1 : ℝ) / (n + 1) * ((n * (n + 1) : ℕ) : ℝ) = ((n : ℕ) : ℝ) := by
        push_cast
        rw [one_div, mul_comm ((n : ℝ) + 1)⁻¹, mul_assoc, mul_inv_cancel₀ hn1, mul_one]
      rw [e, Real.rpow_natCast]
    by_contra hcon
    push_neg at hcon
    have hle := pow_le_pow_left₀ (Real.rpow_nonneg hy _) hcon (n * (n + 1))
    rw [hu, hv] at hle
    have hR : ((n.factorial ^ (n + 1) : ℕ) : ℝ) < (((n + 1).factorial ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    linarith
  have h := gen 2012 (by norm_num)
  have e1 : ((2012 : ℕ) : ℝ) = 2012 := by norm_num
  have e2 : (2012 : ℝ) + 1 = 2013 := by norm_num
  rw [e1, e2] at h
  exact h
