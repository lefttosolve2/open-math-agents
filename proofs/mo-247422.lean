import OMAStatements.S_mo_247422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247422.main := by
  intro n
  exact Real.Gamma_nat_eq_factorial n
