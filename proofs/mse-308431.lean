import OMAStatements.S_mse_308431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_308431.main := by
  intro a b
  exact ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩
