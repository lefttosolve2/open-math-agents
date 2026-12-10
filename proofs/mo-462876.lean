import OMAStatements.S_mo_462876
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_462876.A]
  · rw [Matrix.charpoly_fin_two]
    have ht : (OMA.S_mo_462876.A).trace = 2 := by
      simp [OMA.S_mo_462876.A, Matrix.trace_fin_two]; norm_num
    have hd : (OMA.S_mo_462876.A).det = 0 := by
      simp [OMA.S_mo_462876.A, Matrix.det_fin_two]
    rw [ht, hd]
    simp only [map_zero, add_zero]
    ring
