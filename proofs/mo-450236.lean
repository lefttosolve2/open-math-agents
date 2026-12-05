import OMAStatements.S_mo_450236

namespace OMA.P_mo_450236

open OMA.S_mo_450236

theorem solution : type_of% @OMA.S_mo_450236.main := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, hsq]; norm_num
  have hinv2 : (Real.sqrt 3)⁻¹ * (-1 / Real.sqrt 3) = -(1 / 3) := by
    rw [neg_div, mul_neg, one_div, hinv]
  have hinv3 : (-1 / Real.sqrt 3) * (Real.sqrt 3)⁻¹ = -(1 / 3) := by
    rw [mul_comm, hinv2]
  have hinv4 : (-1 / Real.sqrt 3) * (-1 / Real.sqrt 3) = 1 / 3 := by
    rw [neg_div, neg_mul_neg, one_div, hinv]
  have harccos_pos : 0 < Real.arccos (-1 / 3) := by
    have hlt : Real.arccos 1 < Real.arccos (-1 / 3) :=
      Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    simpa [Real.arccos_one] using hlt
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold dot unitVertex
    rw [Fin.sum_univ_three]
    fin_cases i <;>
      norm_num [vertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        div_mul_div_comm, hsq, hinv, hinv2, hinv3, hinv4]
  · unfold radius
    exact div_pos one_pos harccos_pos
  · intro i j hij
    have hdot : dot i j = -1 / 3 := by
      unfold dot unitVertex
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hij) <;>
        norm_num [vertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          div_mul_div_comm, hsq, hinv, hinv2, hinv3, hinv4]
    refine ⟨hdot, ?_⟩
    rw [hdot, radius, one_div, inv_mul_cancel₀ harccos_pos.ne']

end OMA.P_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main :=
  OMA.P_mo_450236.solution
