import OMAStatements.S_mo_259813

open Matrix Unitary

private theorem traceInvariant {n : Type} [Fintype n] [DecidableEq n]
    (Q : unitary (Matrix n n ℝ)) (X : Matrix n n ℝ) :
    (conjStarAlgAut ℝ _ Q X).trace = X.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem traceDiagProduct {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (d : n → ℝ) :
    (X * diagonal d).trace = ∑ i, X i i * d i := by
  simp [Matrix.trace, Matrix.mul_diagonal]

private theorem traceDiagProductLeft {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (d : n → ℝ) :
    (diagonal d * X).trace = ∑ i, X i i * d i := by
  rw [trace_mul_comm, traceDiagProduct]

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  let U := hB.isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ (star U)
  have hd : e B = diagonal hB.isHermitian.eigenvalues := by
    exact hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hpos : (e A).PosDef := by
    dsimp [e]
    exact (isUnit_coe (U := star U)).posDef_star_right_conjugate_iff.mpr hA
  have htr : (e A).trace = A.trace := traceInvariant _ _
  refine ⟨fun i => div_pos hpos.diag_pos hA.trace_pos, ?_, ?_, ?_⟩
  · change (∑ i, e A i i / A.trace) = 1
    rw [← Finset.sum_div]
    change (e A).trace / A.trace = 1
    rw [htr, div_self hA.trace_pos.ne']
  · change _ = ∑ i, (e A i i / A.trace) * hB.isHermitian.eigenvalues i
    rw [← traceInvariant (star U) (A * B)]
    change (e (A * B)).trace / A.trace = _
    rw [map_mul, hd, traceDiagProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · let V := hA.isHermitian.eigenvectorUnitary
    let f := conjStarAlgAut ℝ _ (star V)
    let d := hA.isHermitian.eigenvalues
    let D := diagonal (diag (f B))
    have hdiag : f A = diagonal d := by
      exact hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hQ : (f B).PosDef := by
      dsimp [f]
      exact (isUnit_coe (U := star V)).posDef_star_right_conjugate_iff.mpr hB
    let B' := f.symm D
    have hB' : f B' = D := f.apply_symm_apply D
    refine ⟨B', ?_, ?_, ?_⟩
    · have hp : D.PosDef := posDef_diagonal_iff.mpr fun _ => hQ.diag_pos
      rw [← hB'] at hp
      dsimp [f] at hp
      exact (isUnit_coe (U := star V)).posDef_star_right_conjugate_iff.mp hp
    · apply f.injective
      rw [map_mul, map_mul]
      change f A * f B' = f B' * f A
      rw [hdiag, hB']
      simp [D, diagonal_mul_diagonal, mul_comm]
    · rw [← traceInvariant (star V) (A * B'), ← traceInvariant (star V) (A * B)]
      change (f (A * B')).trace = (f (A * B)).trace
      rw [map_mul, map_mul, hdiag, hB', traceDiagProductLeft, traceDiagProductLeft]
      simp [D]
