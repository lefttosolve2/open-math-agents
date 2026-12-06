import OMAStatements.S_mo_63555
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro ι _ _ L U V D h
  calc
    V*D*V.transpose = V*(L*U)*D*(L*U).transpose*V.transpose := by rw [h]; simp
    _ = (V*L)*(U*D*U.transpose)*(V*L).transpose := by
      simp only [Matrix.transpose_mul]
      noncomm_ring