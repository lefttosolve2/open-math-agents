import OMAStatements.S_mo_237860
import Mathlib

/- Multiply the two skew matrices entry by entry. -/
theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  have e : ∀ x : ℚ, OMA.S_mo_237860.skew x = !![0, x; -x, 0] := by
    intro x
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e, e, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  constructor <;> simp [ha]
