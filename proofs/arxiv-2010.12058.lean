import OMAStatements.S_arxiv_2010_12058

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_12058.main := by
  intro n s X Y Z _ _ _ hadd hYZ
  have hZY : Z.transpose * Y = 0 := by
    have h := congrArg Matrix.transpose hYZ
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using h
  have hgram : X.transpose * X = Y.transpose * Y + Z.transpose * Z := by
    rw [hadd, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hYZ, hZY, add_zero, zero_add]
  refine ⟨hgram, ?_⟩
  intro Q U V R S T hX hY hZ hQ hU hV _ _ _
  rw [hX, hY, hZ] at hgram
  simpa only [transpose_mul, ← Matrix.mul_assoc,
    show R.transpose * Q.transpose * Q = R.transpose by rw [Matrix.mul_assoc, hQ, mul_one],
    show S.transpose * U.transpose * U = S.transpose by rw [Matrix.mul_assoc, hU, mul_one],
    show T.transpose * V.transpose * V = T.transpose by rw [Matrix.mul_assoc, hV, mul_one]]
    using hgram
