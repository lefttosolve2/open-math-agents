import OMAStatements.S_mo_347216

-- Problem: MO 347216 (a matrix times its adjugate is the determinant times the identity)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_347216.main := by
  intro n A
  exact Matrix.mul_adjugate A
