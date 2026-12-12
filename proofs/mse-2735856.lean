import OMAStatements.S_mse_2735856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2735856.main := by
  intro n
  have h : ∀ j : ℕ, 9 ^ j % 5 = 4 ^ j % 5 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [pow_succ]
  have := h n
  omega
