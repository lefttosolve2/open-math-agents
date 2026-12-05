import OMAStatements.S_mse_1218314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1218314.main := by
  intro x1 y1 x2 y2 hx1 hx1' hy1 hy1' hx2 hx2' hy2 hy2'
  rw [abs_le]
  rcases abs_cases (x1 - x2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases (y1 - y2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> nlinarith
