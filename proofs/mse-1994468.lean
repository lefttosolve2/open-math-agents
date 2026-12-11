import OMAStatements.S_mse_1994468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1994468.main := by
  rintro a b c ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have hpi := Real.pi_pos
  have sa := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have sc := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith)
  have sbc := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < b + c) (by linarith)
  have cos_lt : ∀ x : ℝ, 0 < Real.sin x → Real.cos x < 1 := by
    intro x hx
    nlinarith [Real.sin_sq_add_cos_sq x, Real.neg_one_le_cos x, mul_pos hx hx]
  have ca := cos_lt a sa
  have cb := cos_lt b sb
  have cc := cos_lt c sc
  have cbc := cos_lt (b + c) sbc
  have h1 : Real.sin (a + b + c) = Real.sin a * Real.cos (b + c) + Real.cos a * Real.sin (b + c) := by
    rw [add_assoc, Real.sin_add]
  have h2 : Real.sin (b + c) = Real.sin b * Real.cos c + Real.cos b * Real.sin c := Real.sin_add b c
  rw [div_lt_one (by linarith), h1]
  linarith [mul_lt_mul_of_pos_left cbc sa, mul_lt_mul_of_pos_left ca sbc,
    mul_lt_mul_of_pos_left cc sb, mul_lt_mul_of_pos_left cb sc]
