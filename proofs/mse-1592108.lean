import OMAStatements.S_mse_1592108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1592108.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have key : ∀ j : ℕ, (5 ^ j % 8 = 1 ∧ 3 ^ j % 8 = 1) ∨ (5 ^ j % 8 = 5 ∧ 3 ^ j % 8 = 3) := by
    intro j
    induction j with
    | zero => left; norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; omega
      · left; omega
  rw [Nat.add_sub_cancel, pow_succ]
  rcases key k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
