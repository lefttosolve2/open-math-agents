import OMAStatements.S_mo_344092

open OMA.S_mo_344092 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344092.main) := fun h => by
  have h1 := h 1 1
  unfold mixedDiscriminant hyperdeterminant mixedCoefficient at h1
  rw [Matrix.det_one] at h1
  norm_num [Matrix.one_apply] at h1
