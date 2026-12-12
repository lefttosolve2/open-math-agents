import OMAStatements.S_mo_46039

-- Problem: MO 46039, the curve y^2 = x^3 - x over F_5: j-invariant, the endomorphism i, point count
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)
-- Everything is a finite computation in ZMod 5.

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · decide +kernel
  · intro p
    simp only [onE, iMap]
    revert p
    decide
