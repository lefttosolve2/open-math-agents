import OMAStatements.S_mse_4727465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4727465.main := by
  intro x n
  have h := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) n
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos (-x)
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] at h ⊢ <;> linarith
