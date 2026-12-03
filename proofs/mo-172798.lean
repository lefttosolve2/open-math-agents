import OMAStatements.S_mo_172798

-- Only the 2 by 2 identity on Left to Solve, not the analytic integral.
theorem OMA.solution : type_of% @OMA.S_mo_172798.main := by
  intro a b c d k x y
  simp [Matrix.det_fin_two]
  ring
