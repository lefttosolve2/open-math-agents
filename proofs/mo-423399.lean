import OMAStatements.S_mo_423399
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hh
  field_simp
  ring
