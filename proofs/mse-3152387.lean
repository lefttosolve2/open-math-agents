import OMAStatements.S_mse_3152387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3152387.main := by
  intro a b c ha hb hc h1 h2
  have hba : 0 < b - a := by nlinarith
  have hsq : (2 * b) ^ 2 < (4 * a + c) ^ 2 := by nlinarith [sq_nonneg (4 * a - c)]
  have hlin : 2 * b < 4 * a + c := by nlinarith
  rw [lt_div_iff₀ hba]
  linarith
