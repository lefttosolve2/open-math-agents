import OMAStatements.S_mo_243099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hJ : J * -J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨-1, 1, J, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; simp [Matrix.one_apply_ne hij]
  · exact Matrix.isSymm_one
  · rw [Matrix.det_fin_two_of]; norm_num
  · rw [Matrix.inv_eq_right_inv hJ]; simp
  · rintro ⟨H, hH⟩
    have := congrFun (congrFun hH 0) 0
    simp at this
    norm_num at this
