import OMAStatements.S_mse_1903099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1903099.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hX : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by linear_combination h3
  have hY : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by linear_combination h3
  have key : ∀ n : ℕ, (∃ m : ℤ, (2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n = m) ∧
      (∃ m : ℤ, (2 + Real.sqrt 3) ^ (n + 1) + (2 - Real.sqrt 3) ^ (n + 1) = m) := by
    intro n
    induction n with
    | zero => exact ⟨⟨2, by norm_num⟩, ⟨4, by push_cast; ring⟩⟩
    | succ k ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      refine ⟨⟨b, hb⟩, ⟨4 * b - a, ?_⟩⟩
      push_cast
      rw [← ha, ← hb]
      linear_combination (2 + Real.sqrt 3) ^ k * hX + (2 - Real.sqrt 3) ^ k * hY
  intro n
  exact (key n).1
