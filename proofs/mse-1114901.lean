import OMAStatements.S_mse_1114901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1114901.main := by
  intro x
  first
    | exact ⟨Real.one_lt_exp, Real.exp_lt_one⟩
    | exact ⟨by simpa using Real.exp_lt_exp (x := 0) (y := x), by simpa using Real.exp_lt_exp (x := x) (y := 0)⟩
    | simp
