import OMAStatements.S_mo_249475

namespace OMA.P_mo_249475
open OMA.S_mo_249475

theorem solution :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]
    A*B+B*A = 1 ∧ A*B-B*A = !![1,0;0,-1] ∧ A*B+B*A ≠ A*B-B*A := by
  decide

end OMA.P_mo_249475

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := OMA.P_mo_249475.solution
