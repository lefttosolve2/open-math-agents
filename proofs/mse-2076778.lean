import OMAStatements.S_mse_2076778
import Mathlib

open OMA.S_mse_2076778 in
theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have uniq : ∀ z w : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x, y) →
      place w.1 w.2.1 w.2.2 = (x, y) → w = z := by
    rintro ⟨r, i, j⟩ ⟨r', i', j'⟩ hz hw
    fin_cases r <;> fin_cases r' <;>
      simp [place, cell, Prod.ext_iff] at hz hw ⊢ <;> omega
  have ex : ∃ z : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x, y) := by
    have h5 : (x - 2 * y) % 5 = 0 ∨ (x - 2 * y) % 5 = 1 ∨ (x - 2 * y) % 5 = 2 ∨
        (x - 2 * y) % 5 = 3 ∨ (x - 2 * y) % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h
    · exact ⟨⟨0, (2 * x + y) / 5, (-x + 2 * y) / 5⟩, by simp [place, cell, Prod.ext_iff]; omega⟩
    · exact ⟨⟨1, (2 * (x - 1) + y) / 5, (-(x - 1) + 2 * y) / 5⟩,
        by simp [place, cell, Prod.ext_iff]; omega⟩
    · exact ⟨⟨2, (2 * (x - 2) + y) / 5, (-(x - 2) + 2 * y) / 5⟩,
        by simp [place, cell, Prod.ext_iff]; omega⟩
    · exact ⟨⟨3, (2 * x + (y - 1)) / 5, (-x + 2 * (y - 1)) / 5⟩,
        by simp [place, cell, Prod.ext_iff]; omega⟩
    · exact ⟨⟨4, (2 * (x - 1) + (y - 1)) / 5, (-(x - 1) + 2 * (y - 1)) / 5⟩,
        by simp [place, cell, Prod.ext_iff]; omega⟩
  obtain ⟨z, hz⟩ := ex
  exact ⟨z, hz, fun w hw => uniq z w hz hw⟩
