import OMAStatements.S_mo_275697

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_275697.main := by
  intro n Y U x l _hPD _hU hl hY C X
  have hXeq : X = C * C.transpose := by
    have hD2 : diagonal (fun i => Real.sqrt (l i)) * (diagonal (fun i => Real.sqrt (l i))).transpose =
        diagonal l := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (le_of_lt (hl i))
    have hCC : C * C.transpose = diagonal x * Y * diagonal x := by
      calc
        C * C.transpose
          = (diagonal x * U * diagonal (fun i => Real.sqrt (l i))) *
              ((diagonal (fun i => Real.sqrt (l i))).transpose * U.transpose * (diagonal x).transpose) := by
            simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = diagonal x * U *
              (diagonal (fun i => Real.sqrt (l i)) * (diagonal (fun i => Real.sqrt (l i))).transpose) *
              U.transpose * diagonal x := by
            simp only [diagonal_transpose, Matrix.mul_assoc]
        _ = diagonal x * (U * diagonal l * U.transpose) * diagonal x := by
            rw [hD2]
            simp only [Matrix.mul_assoc]
        _ = diagonal x * Y * diagonal x := by rw [← hY]
    rw [hCC]
    ext i j
    simp only [X, Matrix.hadamard, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hXeq]
    exact Matrix.charpoly_mul_comm C C.transpose
  · intro V W s _hV hW hs hC
    have hWW : W * W.transpose = 1 := mul_eq_one_comm.mp hW
    have hS2 : diagonal s * (diagonal s).transpose = diagonal (fun i => (s i) ^ 2) := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1
      ext i
      ring
    calc
      X = C * C.transpose := hXeq
      _ = (V * diagonal s * W.transpose) * (W * (diagonal s).transpose * V.transpose) := by
          rw [hC]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V * diagonal s * (W.transpose * W) * (diagonal s).transpose * V.transpose := by
          simp only [Matrix.mul_assoc]
      _ = V * (diagonal s * (diagonal s).transpose) * V.transpose := by
          rw [hW, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => (s i) ^ 2) * V.transpose := by rw [hS2]
