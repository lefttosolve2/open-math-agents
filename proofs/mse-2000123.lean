import OMAStatements.S_mse_2000123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2000123.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : ∀ j : ℕ, 10 ^ j % 9 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  rw [show k + 1 - 1 = k by omega, pow_succ]
  have := h k
  omega
