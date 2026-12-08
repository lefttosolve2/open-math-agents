import OMAStatements.S_mse_2836020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2836020.main := by
  have step : ∀ n : ℕ, ((n + 1).factorial : ℝ) * (2 * (n + 1)).factorial / (3 * (n + 1)).factorial ≤
      1 / 2 * ((n.factorial : ℝ) * (2 * n).factorial / (3 * n).factorial) := by
    intro n
    have e1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have e2 : ((2 * (n + 1)).factorial : ℝ) = ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have e3 : ((3 * (n + 1)).factorial : ℝ) =
        ((3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1)) * (3 * n).factorial := by
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [e1, e2, e3]
    have hA : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hB : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
    have hC : (0 : ℝ) < (3 * n).factorial := by exact_mod_cast Nat.factorial_pos _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hq : ((n : ℝ) + 1) * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) ≤
        1 / 2 * ((3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1)) := by
      nlinarith [mul_nonneg hn (sq_nonneg (n : ℝ)), sq_nonneg (n : ℝ)]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hC]
    nlinarith [mul_le_mul_of_nonneg_left hq (mul_pos (mul_pos hA hB) hC).le]
  have bound : ∀ n : ℕ, (n.factorial : ℝ) * (2 * n).factorial / (3 * n).factorial ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc ((m + 1).factorial : ℝ) * (2 * (m + 1)).factorial / (3 * (m + 1)).factorial
          ≤ 1 / 2 * ((m.factorial : ℝ) * (2 * m).factorial / (3 * m).factorial) := step m
        _ ≤ 1 / 2 * (1 / 2 : ℝ) ^ m := by linarith
        _ = (1 / 2 : ℝ) ^ (m + 1) := by ring
  exact squeeze_zero (fun n => by positivity) bound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
