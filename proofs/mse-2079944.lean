import OMAStatements.S_mse_2079944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2079944.main := by
  rintro a ⟨x, y, hx, hy, hxy, fx, fy⟩
  have L : ∀ u : ℝ, u < 0 → u ≠ -1 → u ^ 4 + 2 * a * u ^ 3 + u ^ 2 + 2 * a * u + 1 = 0 → 3 / 4 < a := by
    intro u hu hu1 fu
    by_contra hc
    push_neg at hc
    have hne : u + 1 ≠ 0 := fun h => hu1 (by linarith)
    have h1 : 0 < (u + 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have h2 : 0 < 2 * u ^ 2 - u + 2 := by nlinarith [sq_nonneg u]
    nlinarith [mul_pos h1 h2, mul_nonneg (sub_nonneg.2 hc) (mul_pos (neg_pos.2 hu) (by positivity : (0:ℝ) < u ^ 2 + 1)).le]
  by_cases hx1 : x = -1
  · exact L y hy (fun h => hxy (by rw [hx1, h])) fy
  · exact L x hx hx1 fx
