import OMAStatements.S_mse_1642717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1642717.main := by
  intro n hn
  have bern : ∀ m : ℕ, 1 ≤ m → 2 * (m : ℝ) ^ m ≤ ((m : ℝ) + 1) ^ m := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ 1 / m := (one_div_pos.mpr hm').le
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / m by linarith) m
    have e1 : (m : ℝ) * (1 / m) = 1 := by field_simp
    have e2 : ((m : ℝ) + 1) ^ m = (m : ℝ) ^ m * (1 + 1 / m) ^ m := by rw [← mul_pow, mul_add, mul_one, e1]
    rw [e2]
    have hp := pow_pos hm' m
    have h2 : (2 : ℝ) ≤ (1 + 1 / m) ^ m := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  have main : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ (m / 2) * (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hb := bern m hm
      have hpow : (2 : ℝ) ^ ((m + 1) / 2) ≤ 2 * 2 ^ (m / 2) := by
        rw [← pow_succ']
        first | exact pow_le_pow_right₀ (by norm_num) (by omega) | exact pow_le_pow_right (by norm_num) (by omega)
      push_cast [Nat.factorial_succ]
      calc (2 : ℝ) ^ ((m + 1) / 2) * (((m : ℝ) + 1) * (m.factorial : ℝ)) ≤ 2 * 2 ^ (m / 2) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hpow
            positivity
        _ = 2 * ((m : ℝ) + 1) * (2 ^ (m / 2) * (m.factorial : ℝ)) := by ring
        _ ≤ 2 * ((m : ℝ) + 1) * (m : ℝ) ^ m := by
            apply mul_le_mul_of_nonneg_left ih
            positivity
        _ = ((m : ℝ) + 1) * (2 * (m : ℝ) ^ m) := by ring
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ m := by
            apply mul_le_mul_of_nonneg_left hb
            positivity
        _ = ((m : ℝ) + 1) ^ (m + 1) := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn0 n
  rw [div_le_iff₀ hpos, one_div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have := main n (by omega)
  linarith
