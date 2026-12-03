import OMAStatements.S_mo_283285

open OMA.S_mo_283285

private def toyMat (d : ℝ) : Square 2 := !![3, d; d, 3]

private def toyCoupling : Square 2 := !![1, 1; 1, 1]

private theorem toyToeplitz (a b c : ℝ) : TridiagonalToeplitz (!![a, b; c, a]) := by
  refine ⟨a, b, c, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply]

private theorem toyCommute (a b c d : ℝ) :
    Commute (!![a, b; b, a] : Square 2) !![c, d; d, c] := by
  change (!![a, b; b, a] : Square 2) * !![c, d; d, c] =
    !![c, d; d, c] * !![a, b; b, a]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;> ring

private theorem toySmallDet (x d : ℝ) :
    detAt (toyMat d) x = (x - 3) ^ 2 - d ^ 2 := by
  unfold detAt
  rw [Matrix.det_fin_two]
  simp [toyMat, Matrix.smul_apply, Matrix.sub_apply]
  ring

private theorem toyBlockDet (x d : ℝ) :
    detAt (block (toyMat 1) toyCoupling (toyMat d)) x =
      ((x - 4) * (x - 3 - d) + 4) * (x - 2) * (x - 3 + d) := by
  unfold detAt
  let M : Square 4 :=
    !![x - 3, -1, -1, -1;
       -1, x - 3, -1, -1;
       1, 1, x - 3, -d;
       1, 1, -d, x - 3]
  have hmatrix : x • (1 : Square 4) - block (toyMat 1) toyCoupling (toyMat d) = M := by
    have hzero (h : (0 : Fin 4).val < 2) : Fin.castLT (0 : Fin 4) h = (0 : Fin 2) := rfl
    have hone (h : (1 : Fin 4).val < 2) : Fin.castLT (1 : Fin 4) h = (1 : Fin 2) := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, block, toyMat,
        toyCoupling, Matrix.reindex_apply, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks,
        Matrix.of_apply, hzero, hone]
  have hsum (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
    simp [Fin.sum_univ_succ] <;> abel
  have h0 : M.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![x - 3, -1, -1; 1, x - 3, -d; 1, -d, x - 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![-1, -1, -1; 1, x - 3, -d; 1, -d, x - 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (2 : Fin 4).succAbove =
      !![-1, x - 3, -1; 1, 1, -d; 1, 1, x - 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (3 : Fin 4).succAbove =
      !![-1, x - 3, -1; 1, 1, x - 3; 1, 1, -d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hmatrix, Matrix.det_succ_row_zero, hsum, h0, h1, h2, h3]
  norm_num [M, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The common and opposite directions of a two-entry block give different pairings. -/
theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2, toyMat 1, toyCoupling, toyMat 1, toyMat (-1), 2, 4,
    toyToeplitz 3 1 1, toyToeplitz 1 1 1, toyToeplitz 3 1 1, toyToeplitz 3 (-1) (-1),
    ?_, toyCommute 3 1 1 1, toyCommute 3 1 3 1, toyCommute 1 1 3 1,
    toyCommute 3 1 3 (-1), toyCommute 1 1 3 (-1), ?_, ?_, ?_, by norm_num⟩
  · norm_num [toyMat, Matrix.det_fin_two_of]
  · intro x
    rw [toySmallDet, toySmallDet]
    ring
  · constructor
    · change detAt (block (toyMat 1) toyCoupling (toyMat 1)) 2 = 0
      rw [toyBlockDet]
      norm_num
    · intro x hx
      change detAt (block (toyMat 1) toyCoupling (toyMat 1)) x = 0 at hx
      rw [toyBlockDet] at hx
      have hfactor : 0 < (x - 4) * (x - 3 - 1) + 4 := by nlinarith [sq_nonneg (x - 4)]
      rcases mul_eq_zero.mp hx with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      · linarith
  · constructor
    · change detAt (block (toyMat 1) toyCoupling (toyMat (-1))) 4 = 0
      rw [toyBlockDet]
      norm_num
    · intro x hx
      change detAt (block (toyMat 1) toyCoupling (toyMat (-1))) x = 0 at hx
      rw [toyBlockDet] at hx
      have hfactor : 0 < (x - 4) * (x - 3 - (-1)) + 4 := by
        nlinarith [sq_nonneg (x - 3)]
      rcases mul_eq_zero.mp hx with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      · linarith
