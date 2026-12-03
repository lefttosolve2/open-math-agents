import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  dsimp only
  have hM2 : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ 2 = !![1, 1; 1, 0] + 1 := by
    decide
  refine ⟨by decide, by decide, fun n _ => ?_⟩
  have hpow : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 2) =
      !![1, 1; 1, 0] ^ (n + 1) + !![1, 1; 1, 0] ^ n := by
    rw [pow_add, hM2, mul_add, mul_one, ← pow_succ]
  rw [hpow]
  rfl
