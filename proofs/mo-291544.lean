import OMAStatements.S_mo_291544

-- Averaging cancels the rank-one shift. Apply 4ab ≤ (a+b)² to the two determinants.
theorem OMA.solution : type_of% @OMA.S_mo_291544.main := by
  intro A x
  have am (a b c : ℝ) (h : a + b = 2 * c) : a * b ≤ c ^ 2 := by
    linarith [h ▸ four_mul_le_sq_add a b]
  apply am
  simp [Matrix.det_fin_three]
  ring
