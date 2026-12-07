import OMAStatements.S_mo_402575

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  dsimp only
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
      (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
        Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1 + r) := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    ring
  refine ⟨?_, hsum, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp <;> ring
  · rw [hsum, div_le_iff₀ (by linarith)]
    linarith
