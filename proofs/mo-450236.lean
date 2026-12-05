import OMAStatements.S_mo_450236
import Mathlib

open OMA.S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have angle : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  have dot_formula (i j : Fin 4) : dot i j =
      (vertices i 0 * vertices j 0 + vertices i 1 * vertices j 1 +
       vertices i 2 * vertices j 2) / 3 := by
    simp only [dot, unitVertex, Fin.sum_univ_three, div_mul_div_comm,
      ← add_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  constructor
  · intro i
    rw [dot_formula]
    fin_cases i <;> norm_num [vertices, Matrix.cons_val_two]
  refine ⟨by exact div_pos one_pos angle, ?_⟩
  intro i j hij
  have hdot : dot i j = -1/3 := by
    rw [dot_formula]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [vertices, Matrix.cons_val_two]
  exact ⟨hdot, by rw [hdot, radius, div_mul_cancel₀ _ angle.ne']⟩
