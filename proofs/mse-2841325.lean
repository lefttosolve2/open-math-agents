import OMAStatements.S_mse_2841325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2841325.main := by
  constructor
  · intro a b c d e h1 h2
    have s1 : a + b + c + d = 8 - e := by linarith
    have s2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 16 - e ^ 2 := by linarith
    have key : (8 - e) ^ 2 ≤ 4 * (16 - e ^ 2) := by
      rw [← s1, ← s2]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    nlinarith
  · exact ⟨2, 2, 2, 2, by norm_num, by norm_num⟩
