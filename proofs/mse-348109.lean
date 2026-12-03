import OMAStatements.S_mse_348109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_348109.main := by
  intro α X Y h
  ext x
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx, fun hy => Set.disjoint_left.1 h hx hy⟩
