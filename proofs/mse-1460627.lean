import OMAStatements.S_mse_1460627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1460627.main := by
  intro f hq hi
  have hle : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ x ^ 2 := by
    intro x
    by_cases h : ∃ q : ℚ, (q : ℝ) = x
    · rw [hq x h]
      exact ⟨le_rfl, sq_nonneg x⟩
    · have hirr : Irrational x := by
        rintro ⟨q, hq'⟩
        exact h ⟨q, hq'⟩
      rw [hi x hirr]
      exact ⟨sq_nonneg x, le_rfl⟩
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
    simpa using hc.tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun x => (hle x).1) (fun x => (hle x).2)
