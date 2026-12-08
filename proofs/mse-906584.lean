import OMAStatements.S_mse_906584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_906584.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα : (3 + Real.sqrt 5) ^ 2 = 6 * (3 + Real.sqrt 5) - 4 := by linear_combination h5
  have hβ : (3 - Real.sqrt 5) ^ 2 = 6 * (3 - Real.sqrt 5) - 4 := by linear_combination h5
  have key : ∀ k : ℕ, (∃ a : ℤ, (3 + Real.sqrt 5) ^ k + (3 - Real.sqrt 5) ^ k = a) ∧
      (∃ b : ℤ, (3 + Real.sqrt 5) ^ (k + 1) + (3 - Real.sqrt 5) ^ (k + 1) = b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨2, by norm_num⟩, ⟨6, ?_⟩⟩
      push_cast
      ring
    | succ k ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      refine ⟨⟨b, hb⟩, ⟨6 * b - 4 * a, ?_⟩⟩
      push_cast
      have r : (3 + Real.sqrt 5) ^ (k + 1 + 1) + (3 - Real.sqrt 5) ^ (k + 1 + 1) = 6 * ((3 + Real.sqrt 5) ^ (k + 1) + (3 - Real.sqrt 5) ^ (k + 1)) - 4 * ((3 + Real.sqrt 5) ^ k + (3 - Real.sqrt 5) ^ k) := by
        linear_combination (3 + Real.sqrt 5) ^ k * hα + (3 - Real.sqrt 5) ^ k * hβ
      rw [r, hb, ha]
  intro n
  exact (key n).1
