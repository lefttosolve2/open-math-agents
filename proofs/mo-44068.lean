import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  intro M
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro n _
    have hM : (M : Matrix (Fin 2) (Fin 2) ℕ) = !![1, 1; 1, 0] := rfl
    have hsq : M ^ 2 = M + 1 := by
      rw [hM]; decide
    have key : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      have h1 : M ^ (n + 2) = M ^ n * M ^ 2 := by
        rw [show n + 2 = n + 2 from rfl, pow_add]
      rw [h1, hsq, mul_add, mul_one]
      rw [show M ^ n * M = M ^ (n + 1) from (pow_succ M n).symm]
    rw [key]
    simp [Matrix.add_apply]
