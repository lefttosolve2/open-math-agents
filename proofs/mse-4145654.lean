import OMAStatements.S_mse_4145654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4145654.main := by
  intro X Y f A hf
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact hx ((hf hxy) ▸ hy)
