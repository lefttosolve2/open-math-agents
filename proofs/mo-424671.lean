import OMAStatements.S_mo_424671

namespace OMA.P_mo_424671
open OMA.S_mo_424671

theorem solution :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![Real.cos t,-Real.sin t;Real.sin t,Real.cos t]
    J * J = 1 ∧ J * L * J = -L ∧ (∀ t, J * R t * J = R (-t)) ∧ (-1 : ZMod 2) = 1 := by
  dsimp only
  refine ⟨?_, ?_, fun t => ?_, by decide⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

end OMA.P_mo_424671

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := OMA.P_mo_424671.solution
