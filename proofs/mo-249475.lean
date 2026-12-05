import OMAStatements.S_mo_249475

/-!
# Graded vs ordinary commutator in `1|1` supermatrices (proof of OMA.S_mo_249475.main)
-/

namespace OMA.Proof_mo_249475

open scoped Matrix

lemma main_proof : type_of% @OMA.S_mo_249475.main := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  set B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h11 : (A * B + B * A) 1 1 = (A * B - B * A) 1 1 := congrFun (congrFun h 1) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h11

end OMA.Proof_mo_249475

theorem OMA.solution : type_of% @OMA.S_mo_249475.main :=
  OMA.Proof_mo_249475.main_proof
