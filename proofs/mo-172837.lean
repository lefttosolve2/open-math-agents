import OMAStatements.S_mo_172837

open OMA.S_mo_172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  simp [perturbedPath, Matrix.det_fin_two, Matrix.submatrix]
  ring
