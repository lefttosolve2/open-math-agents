import OMAStatements.S_mo_450236

-- Problem: mo-450236
-- Upstream: formal-conjectures statements/mo-450236.lean (declaration OMA.S_mo_450236.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. dot = (sum of +-1 products)/3: 1 on the diagonal, -1/3 off it; arccos(-1/3) > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdot : ∀ i j, OMA.S_mo_450236.dot i j =
      (∑ k, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro i j
    unfold OMA.S_mo_450236.dot OMA.S_mo_450236.unitVertex
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm, ← sq, h3]
  have hA : 0 < Real.arccos (-1 / 3) := Real.arccos_pos.mpr (by norm_num)
  refine ⟨fun i => ?_, by unfold OMA.S_mo_450236.radius; exact one_div_pos.mpr hA, fun i j hij => ?_⟩
  · rw [hdot]
    fin_cases i <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
  · have hd : OMA.S_mo_450236.dot i j = -1 / 3 := by
      rw [hdot]
      fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;>
        norm_num
    refine ⟨hd, ?_⟩
    rw [hd]
    unfold OMA.S_mo_450236.radius
    exact one_div_mul_cancel hA.ne'
