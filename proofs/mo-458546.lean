import OMAStatements.S_mo_458546

-- Problem: MO 458546 (Birkhoff's theorem: doubly stochastic matrices are the convex hull
-- of the permutation matrices)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_458546.main := by
  intro n
  exact doublyStochastic_eq_convexHull_permMatrix
