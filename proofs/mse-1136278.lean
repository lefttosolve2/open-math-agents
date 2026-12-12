import OMAStatements.S_mse_1136278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1136278.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]
    nlinarith [ih]
