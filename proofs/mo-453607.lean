import OMAStatements.S_mo_453607

namespace OMA.P_mo_453607

open OMA.S_mo_453607

theorem solution : ∀ i : ℤ, (rays i).det = -1 ∧ IsUnit (rays i) := by
  intro i
  refine ⟨by simp [rays, Matrix.det_fin_two], ?_⟩
  let invM : Matrix (Fin 2) (Fin 2) ℤ := !![-1, i; 1, 1 - i]
  refine ⟨⟨rays i, invM, ?_, ?_⟩, rfl⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rays, invM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rays, invM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

end OMA.P_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := OMA.P_mo_453607.solution
