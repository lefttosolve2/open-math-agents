import OMAStatements.S_mse_1841228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1841228.main := by
  intro A R hs ht hd x
  obtain ⟨y, hy⟩ := hd x
  exact ht x y x hy (hs x y hy)
