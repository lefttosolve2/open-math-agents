import OMAStatements.S_mse_2156316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2156316.main := by
  intro n hn
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hα : ((3 + Real.sqrt 17) / 2) ^ 2 = 3 * ((3 + Real.sqrt 17) / 2) + 2 := by
    linear_combination (1 / 4 : ℝ) * h17
  have hβ : ((3 - Real.sqrt 17) / 2) ^ 2 = 3 * ((3 - Real.sqrt 17) / 2) + 2 := by
    linear_combination (1 / 4 : ℝ) * h17
  have hs : (3 + Real.sqrt 17) / 2 + (3 - Real.sqrt 17) / 2 = 3 := by ring
  generalize (3 + Real.sqrt 17) / 2 = α at hα hs ⊢
  generalize (3 - Real.sqrt 17) / 2 = β at hβ hs ⊢
  have key : ∀ j : ℕ, ∃ m k : ℤ, α ^ (j + 1) + β ^ (j + 1) = 2 * (m : ℝ) + 1 ∧
      α ^ (j + 2) + β ^ (j + 2) = 2 * (k : ℝ) + 1 := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, 6, ?_, ?_⟩
      · norm_num <;> linarith
      · norm_num <;> linarith
    | succ j ih =>
      obtain ⟨m, k, h1, h2⟩ := ih
      refine ⟨k, 3 * k + 2 * m + 2, h2, ?_⟩
      have e : α ^ (j + 1 + 2) + β ^ (j + 1 + 2) =
          3 * (α ^ (j + 2) + β ^ (j + 2)) + 2 * (α ^ (j + 1) + β ^ (j + 1)) := by
        linear_combination α ^ (j + 1) * hα + β ^ (j + 1) * hβ
      rw [e, h2, h1]
      push_cast
      ring
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, k, h1, -⟩ := key j
  exact ⟨m, h1⟩
