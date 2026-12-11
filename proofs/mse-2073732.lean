import OMAStatements.S_mse_2073732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2073732.main := by
  intro a h0 hr
  have key : ∀ n : ℕ, 0 ≤ a n ∧ a n < 1 / 2 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      rw [hr]
      constructor
      · positivity
      · nlinarith [ih.1, ih.2]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hr]
  constructor
  · positivity
  · nlinarith [(key m).1, (key m).2]
