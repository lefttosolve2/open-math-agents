import OMAStatements.S_mse_469265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_469265.main := by
  intro α A B C h1 h2 x hx
  rcases h1 hx.1 with hb | hc
  · exact absurd hb hx.2
  · exact hc
