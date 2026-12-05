import OMAStatements.S_mo_263974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y
  simp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [Matrix.det_fin_two]
  · constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simpa using this
    · rintro rfl; rfl
