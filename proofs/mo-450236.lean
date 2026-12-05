import OMAStatements.S_mo_450236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ i j : Fin 4, OMA.S_mo_450236.dot i j
      = (∑ k, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro i j
    simp only [OMA.S_mo_450236.dot, OMA.S_mo_450236.unitVertex]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_mul_div_comm, h3]
  have hpos : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  have hoff : ∀ i j : Fin 4, i ≠ j → OMA.S_mo_450236.dot i j = -1/3 := by
    intro i j hij
    rw [key]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three]; done)
        | (simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [key]
    fin_cases i <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
  · show (0 : ℝ) < 1 / Real.arccos (-1/3)
    exact one_div_pos.mpr hpos
  · intro i j hij
    have h := hoff i j hij
    refine ⟨h, ?_⟩
    rw [h]
    show 1 / Real.arccos (-1/3) * Real.arccos (-1/3) = 1
    exact one_div_mul_cancel (ne_of_gt hpos)
