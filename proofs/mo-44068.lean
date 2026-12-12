import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
  change (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧ _
  have hM : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨by decide, by decide, ?_⟩
  intro n _
  have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
    rw [pow_add M n 2, hM, mul_add, mul_one, pow_succ]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℕ => A 0 0) hpow
