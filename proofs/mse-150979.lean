import OMAStatements.S_mse_150979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_150979.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : 11 ^ (k + 1 + 1) = 121 * 11 ^ k := by ring
  have e2 : 12 ^ (2 * (k + 1) - 1) = 12 * 144 ^ k := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, pow_mul, mul_comm]
    norm_num
  have h : ∀ j : ℕ, 144 ^ j % 133 = 11 ^ j % 133 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [e1, e2]
  have := h k
  omega
