import OMAStatements.S_mo_162432

namespace OMA.P_mo_162432

theorem mapA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_neg] <;> decide

theorem mapB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod =
    !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem idem_one : ∃ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
    e * 1 = 1 * e := by
  refine ⟨!![1, 0; 0, 0], ?_, ?_, ?_, ?_⟩ <;> decide

theorem idem_swap : ∀ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e →
    e * !![0, 1; 1, 0] = !![0, 1; 1, 0] * e → e = 0 ∨ e = 1 := by
  decide

end OMA.P_mo_162432

open OMA.P_mo_162432 in
theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], !![1, -1; 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mapA]; exact idem_one
  · rw [mapB]; exact idem_swap
