import OMAStatements.S_mse_1425736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1425736.main := by
  intro a h1 h2 hr
  have key : ∀ n : ℕ, a (n + 1) = 2 ^ (n + 1) + 3 ^ (n + 1) ∧ a (n + 2) = 2 ^ (n + 2) + 3 ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num [h1, h2]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show k + 1 + 1 = k + 2 by ring]
        exact ih.2
      · have e := hr (k + 3) (by omega)
        rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at e
        rw [show k + 1 + 2 = k + 3 by ring, e, ih.2, ih.1]
        ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).1
