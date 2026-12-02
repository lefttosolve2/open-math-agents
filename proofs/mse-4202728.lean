import OMAStatements.S_mse_4202728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4202728.main := by
  intro α r hE
  funext a c
  apply propext
  constructor
  · rintro ⟨b, h1, h2⟩
    exact hE.trans h1 h2
  · intro h
    exact ⟨c, h, hE.refl c⟩
