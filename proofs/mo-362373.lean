import OMAStatements.S_mo_362373

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  constructor
  · exact Matrix.mul_kronecker_mul A A' B B'
  · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
