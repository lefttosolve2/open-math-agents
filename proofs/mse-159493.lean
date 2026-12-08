import OMAStatements.S_mse_159493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_159493.main := by
  intro f
  constructor
  · rintro ⟨he, ho⟩
    funext x
    have h1 := he x
    have h2 := ho x
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl
    simp
