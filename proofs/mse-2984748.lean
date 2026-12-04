import OMAStatements.S_mse_2984748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2984748.main := by
  intro x hx
  have h1 : (1 : ℝ) - |x| ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have e : (1 - |x| ^ 4) / (1 - |x|) = 1 + |x| + |x| ^ 2 + |x| ^ 3 := by
    rw [div_eq_iff h1]
    ring
  rw [e]
  rcases abs_cases x with ⟨hx', h0⟩ | ⟨hx', h0⟩ <;> rw [hx'] <;> rw [abs_le] <;> constructor <;>
  nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]
