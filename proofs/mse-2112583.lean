import OMAStatements.S_mse_2112583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2112583.main := by
  intro x y z
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases z with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (x + y - z) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  rcases abs_cases (x - y + z) with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
  rcases abs_cases (-x + y + z) with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;>
  linarith
