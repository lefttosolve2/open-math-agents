import OMAStatements.S_mo_330312

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hproj hunit j
  have hjj : (Matrix.conjTranspose u * u) j j = (1 : Matrix (Fin n) (Fin n) R) j j := by
    rw [hunit]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  rw [← hjj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, (hproj i j).1, (hproj i j).2]
