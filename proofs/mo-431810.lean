import OMAStatements.S_mo_431810

open OMA.S_mo_431810

theorem OMA.solution : type_of% @OMA.S_mo_431810.main := by
  intro a b c z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hdiv : a / z = a * z ^ 4 := by
    apply (div_eq_iff hz0).2
    calc
      a = a * z ^ 5 := by rw [hz, mul_one]
      _ = a * z ^ 4 * z := by ring
  refine ⟨fun j => z ^ j.val, by simp, ?_⟩
  funext j
  rw [hdiv]
  fin_cases j <;> simp [periodic, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ring
  · linear_combination -a * hz
  · linear_combination -(a * z) * hz
  · linear_combination -(a * z ^ 2) * hz
  · linear_combination -(a * z ^ 3 + c) * hz
