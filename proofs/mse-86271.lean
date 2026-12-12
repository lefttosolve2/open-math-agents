import OMAStatements.S_mse_86271
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_86271.main := by
  rintro ⟨e⟩
  have h : e ((1 : ℝ), (0 : ℝ)) * e ((0 : ℝ), (1 : ℝ)) = 0 := by
    rw [← map_mul]
    simp
  rcases mul_eq_zero.1 h with h1 | h1
  · have := e.injective (h1.trans (map_zero e).symm)
    simp at this
  · have := e.injective (h1.trans (map_zero e).symm)
    simp at this
