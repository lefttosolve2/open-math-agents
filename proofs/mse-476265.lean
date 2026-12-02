import OMAStatements.S_mse_476265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_476265.main := by
  intro c h0 h1
  exact ⟨by positivity, by nlinarith, h1⟩
