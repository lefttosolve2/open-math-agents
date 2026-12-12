import OMAStatements.S_mse_1116903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1116903.main := by
  intro a b c d ha hb hc hd
  have e : ∀ x y : ℝ, 0 < x → 0 < y → 1 / (1 / x + 1 / y) = x * y / (x + y) := by
    intro x y hx hy
    rw [div_add_div _ _ hx.ne' hy.ne', one_div_div, one_mul, mul_one, add_comm y x]
  rw [e a b ha hb, e c d hc hd, e (a + c) (b + d) (by linarith) (by linarith)]
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hS : 0 < a + c + (b + d) := by linarith
  rw [div_add_div _ _ hab.ne' hcd.ne', div_le_div_iff₀ (mul_pos hab hcd) hS]
  nlinarith [sq_nonneg (a * d - b * c)]
