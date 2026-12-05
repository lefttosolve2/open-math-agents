import OMAStatements.S_mse_3407333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3407333.main := by
  rintro α β ⟨f⟩
  exact ⟨⟨Set.image f, Set.image_injective.2 f.injective⟩⟩
