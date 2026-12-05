import OMAStatements.S_mse_2247413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2247413.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : 3 ^ (2 * (k + 1) + 1) = 27 * 9 ^ k := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, pow_add, pow_mul, mul_comm]
    norm_num
  have h9 : ∀ j : ℕ, 9 ^ j % 7 = 2 ^ j % 7 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [e, Nat.add_sub_cancel]
  have := h9 k
  omega
