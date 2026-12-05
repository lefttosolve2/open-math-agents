import OMAStatements.S_mo_450236
open OMA.S_mo_450236
namespace OMAAux_S_mo_450236

theorem main_aux : (∀ i : Fin 4, dot i i = 1) ∧ radius > 0 ∧
  (∀ i j : Fin 4, i ≠ j → dot i j = -1/3 ∧ radius * Real.arccos (dot i j) = 1)  := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ i j : Fin 4, OMA.S_mo_450236.dot i j = (∑ k, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro i j
    unfold OMA.S_mo_450236.dot OMA.S_mo_450236.unitVertex
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm, h3]
  have hac : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · rw [key]
    fin_cases i <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
  · unfold OMA.S_mo_450236.radius
    positivity
  · have e : OMA.S_mo_450236.dot i j = -1/3 := by
      rw [key]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num)
    refine ⟨e, ?_⟩
    rw [e]
    unfold OMA.S_mo_450236.radius
    exact one_div_mul_cancel hac.ne'
end OMAAux_S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by exact @OMAAux_S_mo_450236.main_aux
