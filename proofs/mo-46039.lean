import OMAStatements.S_mo_46039

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, by decide⟩
  · have h : (4 * (-1 : ZMod 5) ^ 3 + 27 * 0 ^ 2) = 1 := by decide
    rw [h, ZMod.inv_one, mul_one]
    decide
  · unfold onE iMap
    decide
