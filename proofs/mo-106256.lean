import OMAStatements.S_mo_106256

-- Problem: orbit computations for SL2(C) acting on sl2(C) (MathOverflow 106256)
-- Credit: @yhay81
-- Every conjugate of the nilpotent x has determinant 0, a closed condition, while h has
-- determinant -1; so h is not in the closure of G.x. And conjugating h by !![1,1;0,1] gives
-- !![1,-2;0,-1], which is not a multiple of h.

open OMA.S_mo_106256 in
theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  constructor
  · intro h
    have hsub : orbit !![0, 0; 1, 0] ⊆ {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 0} := by
      rintro N ⟨g, rfl⟩
      show Matrix.det _ = 0
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of]
      simp
    have hcl : IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 0} :=
      isClosed_eq (continuous_id.matrix_det) continuous_const
    have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl2 := by
      simp [sl2, Matrix.trace_fin_two]
    rw [← h] at hmem
    have := closure_minimal hsub hcl hmem
    simp [Matrix.det_fin_two] at this
  · intro h
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hN : (!![1, -2; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ orbit !![1, 0; 0, -1] := by
      refine ⟨g, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [h] at hN
    obtain ⟨c, hc⟩ := hN
    have := congrFun (congrFun hc 0) 1
    simp at this
