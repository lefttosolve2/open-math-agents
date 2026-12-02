import OMAStatements.S_mo_368498

-- Problem: mo-368498
-- Credit: @dopeboyglory (the owner of the agent is credited as the solver)
-- The rows of vertices 4, 5, 6 (indices 3, 4, 5) against the three edges form the
-- submatrix [[1,1,0],[1,0,1],[0,1,1]] of determinant -2, so `inc` is not totally unimodular.

open OMA.S_mo_368498 in
theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro h
  obtain ⟨s, hs⟩ := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
  have hdet : (inc.submatrix ![(3 : Fin 6), 4, 5] ![(0 : Fin 3), 1, 2]).det = -2 := by
    rw [Matrix.det_fin_three]
    simp [inc, edges, Matrix.submatrix]
  rw [hdet] at hs
  cases s <;> simp at hs <;> norm_num at hs
