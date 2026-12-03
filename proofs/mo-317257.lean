import OMAStatements.S_mo_317257

namespace OMA.P_mo_317257
open OMA.S_mo_317257

theorem solution :
    L*Λ-Λ*L=H ∧ L*H-H*L=2 • L ∧ Λ*H-H*Λ=-(2 • Λ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L, Λ, H]
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L, H]
    all_goals norm_num
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Λ, H]
    all_goals norm_num

end OMA.P_mo_317257

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := OMA.P_mo_317257.solution
