import OMAStatements.S_mse_1766378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1766378.main := by
  intro a b c d ha hb hc hd
  have key : ∀ x y : ℝ, 0 < x → 0 < y → 4 / (x + y) ≤ 1 / x + 1 / y := by
    intro x y hx hy
    rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  have k1 := mul_le_mul_of_nonneg_left (key (a + b) (c + d) (by positivity) (by positivity)) (show (0 : ℝ) ≤ a + c by positivity)
  have k2 := mul_le_mul_of_nonneg_left (key (b + c) (d + a) (by positivity) (by positivity)) (show (0 : ℝ) ≤ b + d by positivity)
  have e1 : (a + c) / (a + b) + (c + a) / (c + d) = (a + c) * (1 / (a + b) + 1 / (c + d)) := by ring
  have e2 : (b + d) / (b + c) + (d + b) / (d + a) = (b + d) * (1 / (b + c) + 1 / (d + a)) := by ring
  have hs1 : a + b + (c + d) ≠ 0 := by positivity
  have hs2 : b + c + (d + a) ≠ 0 := by positivity
  have e3 : (a + c) * (4 / (a + b + (c + d))) + (b + d) * (4 / (b + c + (d + a))) = 4 := by
    field_simp
    ring
  linarith
