import OMAStatements.S_mse_4581766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4581766.main := by
  constructor
  · exact ⟨39 / 15, 26 / 15, 13 / 15, by norm_num, by norm_num⟩
  · rintro d ⟨a, b, c, h1, h2⟩
    have hcs : (14 - d) ^ 2 ≤ 14 * (14 - d ^ 2) := by
      have e1 : 3 * a + 2 * b + c = 14 - d := by linarith
      have e2 : a ^ 2 + b ^ 2 + c ^ 2 = 14 - d ^ 2 := by linarith
      rw [← e1, ← e2]
      nlinarith [sq_nonneg (3 * b - 2 * a), sq_nonneg (3 * c - a), sq_nonneg (2 * c - b)]
    by_contra hd
    push_neg at hd
    nlinarith [mul_pos (by linarith : (0 : ℝ) < d) (by linarith : (0 : ℝ) < 15 * d - 28)]
