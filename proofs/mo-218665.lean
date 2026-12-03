import OMAStatements.S_mo_218665

namespace OMA.P_mo_218665
open OMA.S_mo_218665 Matrix

theorem solution : ∀ a b : ℝ, 0 < a → 0 < b →
    (L a b * L a b) 0 2 = a * b ∧ 0 < (L a b * L a b) 0 2 ∧
    (∀ i : Fin 3, ∑ j : Fin 3, L a b i j = 0) := by
  intro a b ha hb
  have h02 : (L a b * L a b) 0 2 = a * b := by
    simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h02, by rw [h02]; exact mul_pos ha hb, fun i => ?_⟩
  fin_cases i <;> simp [L, Fin.sum_univ_three]

end OMA.P_mo_218665

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := OMA.P_mo_218665.solution
