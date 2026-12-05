import OMAStatements.S_mse_2203156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2203156.main := by
  intro n x y z _ _ _ _ h
  have hE : Even (x * y * z) := by
    have h1 : Even ((2 * n + 1) * (x * y * z)) := by
      refine ⟨x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x, ?_⟩
      linear_combination -h
    rcases Int.even_mul.mp h1 with h2 | h2
    · exact absurd h2 (Int.not_even_iff_odd.mpr ⟨n, rfl⟩)
    · exact h2
  obtain ⟨w, hw⟩ := hE
  refine ⟨w, ?_⟩
  have h2 : 2 * (x ^ 3 + y ^ 3 + z ^ 3) = 2 * (((2 * n + 1) * (x + y + z) + 6) * w) := by
    linear_combination (x + y + z) * h + ((2 * n + 1) * (x + y + z) + 6) * hw
  linarith
