import OMAStatements.S_mse_1457443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1457443.main := by
  intro x h1 h2
  first
    | exact Real.tan_arcsin x
    | rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) (by linarith), Real.cos_arcsin]
