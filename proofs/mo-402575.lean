import OMAStatements.S_mo_402575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  have h1 : (1 - r ^ 2) ≠ 0 := by nlinarith
  have h2 : (1 + r) ≠ 0 := by linarith
  have hs : (1 / (1 - r ^ 2) + -r / (1 - r ^ 2)) + (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2))
      = 2 / (1 + r) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact hs
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hs, div_le_iff₀ (by linarith)]
    linarith
