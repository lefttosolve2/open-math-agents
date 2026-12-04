import OMAStatements.S_mo_284164

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul_sum]
