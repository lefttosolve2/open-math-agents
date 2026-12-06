import OMAStatements.S_mo_266152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : b < Real.sqrt (a^2+b^2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : a < Real.sqrt (a^2+b^2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  constructor <;> linarith
