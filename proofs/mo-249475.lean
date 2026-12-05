import OMAStatements.S_mo_249475
open OMA.S_mo_249475
open scoped Matrix
namespace OMAAux_S_mo_249475

theorem main_aux :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]
    A*B+B*A = 1 ∧ A*B-B*A = !![1,0;0,-1] ∧ A*B+B*A ≠ A*B-B*A  := by
  intro A B
  have h1 : A*B+B*A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : A*B-B*A = !![1,0;0,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this
end OMAAux_S_mo_249475

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by exact @OMAAux_S_mo_249475.main_aux
