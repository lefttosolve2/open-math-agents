import FormalConjectures.WrittenOnTheWallII.Test

/-! Factor the star spectrum directly after the rank-two matrix reduction. -/

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.Star5_cvetkovic := by
  let A : Matrix (Fin 1 ⊕ Fin 5) (Fin 2) ℝ := fun i j =>
    if i.isLeft = (j == 0) then 1 else 0
  let B : Matrix (Fin 2) (Fin 1 ⊕ Fin 5) ℝ := fun i j =>
    if j.isRight = (i == 0) then 1 else 0
  have hA : Star5.adjMatrix ℝ = A * B := by
    ext i j
    rw [adjMatrix_apply, Matrix.mul_apply]
    cases i <;> cases j <;>
      norm_num [Star5, completeBipartiteGraph_adj, Fin.sum_univ_two, A, B]
  have hB : B * A = !![0, 5; 1, 0] := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, A, B]
  have hpoly : (Star5.adjMatrix ℝ).charpoly =
      (({0, 0, 0, 0, Real.sqrt 5, -Real.sqrt 5} : Multiset ℝ).map (X - C ·)).prod := by
    rw [hA, Matrix.charpoly_mul_comm_of_le _ _ (by decide), hB]
    norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.one_apply]
    have hs : (C (Real.sqrt 5) : ℝ[X])^2 = C 5 := by norm_num [← map_pow]
    ring_nf
    rw [hs]
  unfold cvetkovic
  rw [hpoly, roots_multiset_prod_X_sub_C]
  have hr : 0 < Real.sqrt 5 := by positivity
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hr,
    hr.ne, hr.ne', hr.asymm]
