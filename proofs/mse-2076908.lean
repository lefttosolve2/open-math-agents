import OMAStatements.S_mse_2076908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2076908.main := by
  intro a b c h
  have key : ∀ x : ℝ, a + b * x + c * x ^ 2 = 0 := by
    intro x
    have hx := Real.exp_pos x
    have h' : (a + b * x + c * x ^ 2) * Real.exp x = 0 := by linear_combination h x
    exact (mul_eq_zero.mp h').resolve_right hx.ne'
  have k0 := key 0
  have k1 := key 1
  have k2 := key (-1)
  refine ⟨by linarith, by linarith, by linarith⟩
