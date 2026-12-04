import OMAStatements.S_mo_263974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (!![1, x + y; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1] * !![1, y; 0, 1]
    rw [Matrix.mul_fin_two]
    simp [add_comm]
  · show (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R).det = 1
    simp [Matrix.det_fin_two]
  · intro h
    have h' : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, y; 0, 1] := h
    have := congrFun (congrFun h' 0) 1
    simpa using this
  · intro h
    rw [h]
