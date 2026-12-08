import OMAStatements.S_mo_44068

open OMA.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
  change (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
    ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0
  have hM : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [M]
  · rw [hM]
    norm_num [M]
  · intro n _
    have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      calc
        M ^ (n + 2) = M ^ n * M ^ 2 := pow_add M n 2
        _ = M ^ n * (M + 1) := by rw [hM]
        _ = M ^ n * M + M ^ n := by rw [mul_add, mul_one]
        _ = M ^ (n + 1) + M ^ n := by rw [pow_succ]
    rw [hpow]
    rfl
