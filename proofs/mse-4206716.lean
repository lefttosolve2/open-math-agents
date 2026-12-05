import OMAStatements.S_mse_4206716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4206716.main := by
  rintro n ⟨k, rfl⟩
  have key : ∀ k : ℕ, (2 ^ (2 * k + 1) % 9 = 2 ∧ 5 ^ (2 * k + 1) % 9 = 5) ∨
      (2 ^ (2 * k + 1) % 9 = 8 ∧ 5 ^ (2 * k + 1) % 9 = 8) ∨
      (2 ^ (2 * k + 1) % 9 = 5 ∧ 5 ^ (2 * k + 1) % 9 = 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ j ih =>
      have e1 : 2 ^ (2 * (j + 1) + 1) = 2 ^ (2 * j + 1) * 4 := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]
        norm_num
      have e2 : 5 ^ (2 * (j + 1) + 1) = 5 ^ (2 * j + 1) * 25 := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]
        norm_num
      rw [e1, e2]
      generalize 2 ^ (2 * j + 1) = A at ih ⊢
      generalize 5 ^ (2 * j + 1) = B at ih ⊢
      omega
  have hk := key k
  generalize 2 ^ (2 * k + 1) = A at hk ⊢
  generalize 5 ^ (2 * k + 1) = B at hk ⊢
  omega
