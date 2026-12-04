import OMAStatements.S_mo_263974
import Mathlib

-- Upper unitriangular 2x2 matrices: direct computation; the (0,1) entry recovers t.

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ?_⟩
  · show (!![1, x + y; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1] * !![1, y; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · show (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R).det = 1
    simp [Matrix.det_fin_two]
  · constructor
    · intro h
      have h1 := congrFun (congrFun h 0) 1
      simpa [u] using h1
    · rintro rfl
      rfl
