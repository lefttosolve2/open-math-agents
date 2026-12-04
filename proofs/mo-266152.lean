import OMAStatements.S_mo_266152
import Mathlib

/- Each leg is shorter than the hypotenuse `√(a² + b²)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : b < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.lt_sqrt hb.le]
    nlinarith
  have h2 : a < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.lt_sqrt ha.le]
    nlinarith
  constructor <;> linarith
