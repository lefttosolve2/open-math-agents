import FormalConjectures.WrittenOnTheWallII.Test

/-! The star has one positive root, one negative root, and four zero roots. -/

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.Star5_cvetkovic := by
  let A : Matrix (Fin 1 ⊕ Fin 5) (Fin 2) ℝ := fun i j =>
    if i.isLeft = (j == 0) then 1 else 0
  let B : Matrix (Fin 2) (Fin 1 ⊕ Fin 5) ℝ := fun i j =>
    if j.isRight = (i == 0) then 1 else 0
  have hA : Star5.adjMatrix ℝ = A * B := by
    ext i j
    rw [adjMatrix_apply, mul_apply]
    cases i <;> cases j <;>
      norm_num [Star5, completeBipartiteGraph_adj, Fin.sum_univ_two, A, B]
  have hB : B * A = !![0, 5; 1, 0] := by
    ext i j
    rw [mul_apply, Fintype.sum_sum_type]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, A, B]
  let r := Real.sqrt 5
  let eigenvalues : Multiset ℝ := ↑([r, -r, 0, 0, 0, 0] : List ℝ)
  have rpos : 0 < r := by dsimp [r]; positivity
  have hs : C r ^ 2 = C 5 := by rw [← map_pow, Real.sq_sqrt (by norm_num)]
  suffices h : (Star5.adjMatrix ℝ).charpoly = (eigenvalues.map (X - C ·)).prod by
    rw [cvetkovic, h, roots_multiset_prod_X_sub_C]
    simp [eigenvalues, rpos, rpos.ne, rpos.ne', rpos.asymm]
  rw [hA, charpoly_mul_comm_of_le _ _ (by decide), hB]
  norm_num [charpoly, charmatrix, det_fin_two, one_apply, eigenvalues]
  linear_combination X^4 * hs
