import OMAStatements.S_mse_2077674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2077674.main := by
  intro x h1 h2
  exact Real.arcsin_eq_arctan ⟨h1, h2⟩
