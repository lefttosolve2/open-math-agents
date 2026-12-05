import OMAStatements.S_mse_644861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_644861.main := by
  rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  refine ⟨(a + 2 * b) * (c + 2 * d) + 3 * b * d - 2 * ((a + 2 * b) * d + b * (c + 2 * d)),
    (a + 2 * b) * d + b * (c + 2 * d), ?_⟩
  ring
