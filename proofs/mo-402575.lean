import OMAStatements.S_mo_402575

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1 K J
  have h1 : (1 : ℝ) - r ^ 2 ≠ 0 := by nlinarith
  have h1p : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 1 + r := by linarith
  have hsum : (∑ i, ∑ j, J i j) = 2 / (1 + r) := by
    simp only [J, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [div_add_div _ _ h1 h1, div_add_div _ _ h1 h1, div_add_div _ _ (mul_ne_zero h1 h1) (mul_ne_zero h1 h1),
      div_eq_div_iff (by positivity) h2.ne']
    ring
  refine ⟨?_, hsum, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · rw [hsum, div_le_iff₀ h2]
    linarith
