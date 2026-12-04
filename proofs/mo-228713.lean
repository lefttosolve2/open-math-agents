import OMAStatements.S_mo_228713
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h2 : f 2 = f 1 := by rw [← h 1]; rfl
  have h4 : f 4 = f 2 := by rw [← h 2]; rfl
  have h3 : f 3 = f 4 := by rw [← h 4]; rfl
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3.trans (h4.trans h2)
  · exact h4.trans h2
