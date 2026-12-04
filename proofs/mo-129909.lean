import OMAStatements.S_mo_129909

open Matrix Finset OMA.S_mo_129909

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  classical
  let w (r : Fin (k + 1)) : R :=
    (-1 : R) ^ (r : ℕ) * (Matrix.of fun i l : Fin k => v (r.succAbove i) (j l)).det
  have he : detVec v j = ∑ r, w r • v r := by
    funext i
    rw [detVec, det_succ_column_zero, Finset.sum_apply]
    apply sum_congr rfl
    intro r _
    simp [w, Matrix.submatrix, mul_right_comm]
  refine ⟨?_, fun l => ?_⟩
  · rw [he]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  · apply det_zero_of_column_eq (i := (0 : Fin (k + 1))) (j := l.succ)
    · exact (Fin.succ_ne_zero l).symm
    · intro r
      simp
