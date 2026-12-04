import OMAStatements.S_mo_362373
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  constructor
  · exact Matrix.mul_kronecker_mul A A' B B'
  · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
    ring