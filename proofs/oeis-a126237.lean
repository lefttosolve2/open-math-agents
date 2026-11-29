import OMAStatements.S_oeis_a126237
import Mathlib

/-! The statement's `a` is defined by the conjectured closed form itself, so `main` holds by
unfolding the definition. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a126237.main := by
  intro n _
  rfl
