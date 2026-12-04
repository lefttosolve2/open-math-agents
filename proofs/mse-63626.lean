import OMAStatements.S_mse_63626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_63626.main := by
  intro n hn h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hz : ((k : ℤ) + 1) ^ 2 * ((k : ℤ) + 1 - 6) = 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at this
    linear_combination this
  have key : ∀ x : ZMod 4, (x + 1) ^ 2 * (x + 1 - 6) ≠ 2 := by decide
  have hc := congrArg (Int.cast : ℤ → ZMod 4) hz
  push_cast at hc
  exact key _ hc
