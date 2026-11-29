import OMAStatements.S_mo_349265

-- Problem: mo-349265
-- Credit: @zimmmo
-- The matrix is the outer product of (3, 4, 5) and (5, 12, 13); every claim is a finite check.

theorem OMA.solution : type_of% @OMA.S_mo_349265.main := by
  refine ⟨fun i j => (![3, 4, 5] : Fin 3 → ℕ) i * (![5, 12, 13] : Fin 3 → ℕ) j,
    fun i j => rfl, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
