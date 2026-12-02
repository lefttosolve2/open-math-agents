import OMAStatements.S_mse_1251779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1251779.main := by
  intro A B C D h1 h2 ha hb
  exact h2 ha (h1 ha hb)
