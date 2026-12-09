import OMAStatements.S_mse_97783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_97783.main := by
  rintro ⟨a, b, ha, hb, h⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = Real.sqrt (a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  rw [← hsd] at h
  have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hsd]
    exact Real.sq_sqrt (by positivity)
  have e : (a ^ 3 + b ^ 3) ^ 2 = (a ^ 2 + b ^ 2) ^ 3 := by
    rw [← h, ← hs2]
    ring
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hab : 0 < a ^ 2 * b ^ 2 := mul_pos ha2 hb2
  have hq : 0 < 3 * a ^ 2 - 2 * a * b + 3 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_pos hab hq, e]
