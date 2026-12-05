import OMAStatements.S_mse_2894525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2894525.main := by
  intro a b c hf x hx1 hx2
  obtain ⟨p1, p2⟩ := abs_le.mp (hf 1 (by norm_num) (by norm_num))
  obtain ⟨q1, q2⟩ := abs_le.mp (hf (-1) (by norm_num) (by norm_num))
  obtain ⟨r1, r2⟩ := abs_le.mp (hf 0 (by norm_num) (by norm_num))
  norm_num at p1 p2 q1 q2 r1 r2
  have ha : 0 ≤ 1 + x := by linarith
  have hb : 0 ≤ 1 - x := by linarith
  have hq : 0 ≤ (1 - x) * (1 + x) := mul_nonneg hb ha
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1 - c by linarith) hq, mul_nonneg (show 0 ≤ a + b + c + 1 by linarith) ha,
      mul_nonneg (show 0 ≤ a - b + c + 1 by linarith) hb, sq_nonneg x]
  · nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) hq, mul_nonneg (show 0 ≤ 1 - (a + b + c) by linarith) ha,
      mul_nonneg (show 0 ≤ 1 - (a - b + c) by linarith) hb, sq_nonneg x]
