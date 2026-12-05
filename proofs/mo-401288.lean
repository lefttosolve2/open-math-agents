import OMAStatements.S_mo_401288

namespace OMA.P_mo_401288

open OMA.S_mo_401288
open Matrix

theorem solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro A htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H]
    exact eq_neg_of_add_eq_zero_right htr

end OMA.P_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main :=
  OMA.P_mo_401288.solution
