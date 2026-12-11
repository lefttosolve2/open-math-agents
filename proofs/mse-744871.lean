import OMAStatements.S_mse_744871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_744871.main := by
  intro a h1 h2 hr
  have key : ∀ n : ℕ, 2 ^ (n + 1) ∣ a (n + 1) ∧ 2 ^ (n + 2) ∣ a (n + 2) := by
    intro n
    induction n with
    | zero => norm_num [h1, h2]
    | succ k ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      obtain ⟨u, hu⟩ := ih.1
      obtain ⟨v, hv⟩ := ih.2
      rw [hr (k + 1 + 2) (by omega), show k + 1 + 2 - 1 = k + 2 by omega,
        show k + 1 + 2 - 2 = k + 1 by omega, hu, hv]
      exact ⟨u + v, by ring⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1
