import OMAStatements.S_mo_315215

-- Problem: Approximate Simultaneous Diagonalization of Non-Hermitian Matrices
-- Credit: @ogawa-tdu

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W _ hWV
  have cancel (X : Matrix (Fin n) (Fin n) ℂ) : W * (V * X) = X := by
    rw [← mul_assoc, hWV, one_mul]
  constructor
  · intro h
    have back := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => W * X * V) h
    simpa only [mul_assoc, cancel, hWV, mul_one] using back
  · intro h
    have forward := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => V * X * W) h
    simpa only [mul_assoc, cancel] using forward
