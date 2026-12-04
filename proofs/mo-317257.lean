import OMAStatements.S_mo_317257

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  open OMA.S_mo_317257 in
  have hL : L = !![0,0;1,0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hΛ : Λ = !![0,-1;0,0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH : H = !![1,0;0,-1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hL, hΛ, hH]
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j) <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
