import OMAStatements.S_mo_191593
import Mathlib

open OMA.S_mo_191593

private def square : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 9, 7, 8, 5, 6, 2, 4, 3, 1],
    ![8, 1, 9, 7, 6, 3, 4, 0, 5, 2],
    ![9, 6, 2, 4, 8, 7, 3, 5, 1, 0],
    ![4, 0, 5, 3, 9, 1, 8, 2, 6, 7],
    ![3, 5, 1, 2, 4, 9, 7, 6, 0, 8],
    ![2, 4, 3, 9, 0, 5, 1, 8, 7, 6],
    ![7, 2, 8, 5, 1, 0, 6, 9, 4, 3],
    ![6, 8, 0, 1, 3, 2, 5, 7, 9, 4],
    ![1, 7, 6, 0, 2, 4, 9, 3, 8, 5],
    ![5, 3, 4, 6, 7, 8, 0, 1, 2, 9]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨square, (fun i j => square j i), ?_, ?_, ?_⟩
  · unfold IsLatin Function.Injective
    decide +kernel
  · unfold IsLatin Function.Injective
    decide +kernel
  · unfold Orthogonal Function.Injective
    decide +kernel
