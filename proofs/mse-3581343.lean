import OMAStatements.S_mse_3581343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3581343.main := by
  intro x
  rcases abs_cases (3 * x - 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (2 * x - 3) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases (x + 5) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rw [h1, h2, h3] <;>
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ => by linarith⟩
