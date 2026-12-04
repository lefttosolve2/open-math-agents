import OMAStatements.S_mse_1068494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1068494.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨k + 1, ?_⟩
  have h : ∀ k : ℕ, (k + 2).choose 2 + (k + 1).choose 2 = (k + 1) * (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ j ih =>
      show (j + 3).choose 2 + (j + 2).choose 2 = (j + 2) * (j + 2)
      have e1 : (j + 3).choose 2 = (j + 2).choose 1 + (j + 2).choose 2 := Nat.choose_succ_succ (j + 2) 1
      have e2 : (j + 2).choose 2 = (j + 1).choose 1 + (j + 1).choose 2 := Nat.choose_succ_succ (j + 1) 1
      rw [Nat.choose_one_right] at e1 e2
      nlinarith [ih, e1, e2]
  rw [show k + 2 - 1 = k + 1 by omega]
  exact h k
