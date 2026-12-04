import OMAStatements.S_mo_330312
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hu h j
  have h1 := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hu i j).1, (hu i j).2]
