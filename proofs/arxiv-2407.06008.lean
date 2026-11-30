import OMAStatements.S_arxiv_2407_06008

open Polynomial OMA.S_arxiv_2407_06008

lemma sub0 (n : ℕ) : (qIntersectionMatrix (n+2)).submatrix Fin.succ (Fin.succAbove 0)
    = qIntersectionMatrix (n+1) := by
  ext i j
  simp [qIntersectionMatrix, Fin.ext_iff]

lemma sub1 (n : ℕ) : ((qIntersectionMatrix (n+2)).submatrix Fin.succ (Fin.succAbove 1)).det
    = -X * (qIntersectionMatrix n).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h : ∀ i : Fin n, ((qIntersectionMatrix (n+2)).submatrix Fin.succ (Fin.succAbove 1))
      i.succ 0 = 0 := by
    intro i
    simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove, Fin.lt_def]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h2 : ((qIntersectionMatrix (n+2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      (Fin.succAbove 0) Fin.succ = qIntersectionMatrix n := by
    ext i j
    simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove, Fin.lt_def]
  rw [h2]
  simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove, Fin.lt_def]

lemma rec2 (n : ℕ) : (qIntersectionMatrix (n+2)).det =
    (1 + X^2) * (qIntersectionMatrix (n+1)).det - X^2 * (qIntersectionMatrix n).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∀ i : Fin n, qIntersectionMatrix (n+2) 0 i.succ.succ = 0 := by
    intro i
    simp [qIntersectionMatrix, Fin.ext_iff]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [sub0]
  have e : (Fin.succ (0 : Fin (n+1))) = 1 := rfl
  rw [e, sub1]
  simp [qIntersectionMatrix, Fin.ext_iff]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06008.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp [Matrix.det_unique, qIntersectionMatrix, Finset.sum_range_succ]
    | m + 2 =>
      rw [rec2, ih m (by omega), ih (m+1) (by omega)]
      simp only [Finset.sum_range_succ]
      ring
