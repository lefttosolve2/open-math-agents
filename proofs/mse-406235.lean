import OMAStatements.S_mse_406235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406235.main := by
  intro F U _ _ _ p q h1 h2
  have hp : p * p = p := by
    have h3 := congrArg (p * ·) h1
    simp only [mul_add, mul_one, h2, add_zero] at h3
    exact h3
  refine ⟨hp, ?_⟩
  have hq : q = 1 - p := by rw [← h1]; abel
  rw [hq, sub_mul, one_mul, hp, sub_self]
