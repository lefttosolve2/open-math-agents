import OMAStatements.S_mo_371274

-- Problem: mo-371274
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have key : ((X+W) * B * (X+W).transpose) * (X+W) = X + W := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [eq_sub_iff_add_eq, ← Matrix.mul_add, key]
