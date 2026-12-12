import OMAStatements.S_mse_94719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_94719.main := by
  intro n k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => simp
  | succ m =>
    have := Nat.add_one_mul_choose_eq m j
    simp only [Nat.add_sub_cancel]
    linarith [this]
