import OMAStatements.S_mse_3292475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3292475.main := by
  intro f h1 h2 hr
  have key : ∀ m : ℕ, f (m + 1) = 4 ^ (m + 1) - 3 ^ (m + 1) ∧ f (m + 2) = 4 ^ (m + 2) - 3 ^ (m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨by norm_num [h1], by norm_num [h2]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hr (k + 1 + 2) (by omega)]
      have e1 : k + 1 + 2 - 1 = k + 2 := by omega
      have e2 : k + 1 + 2 - 2 = k + 1 := by omega
      rw [e1, e2, ih.1, ih.2]
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1
