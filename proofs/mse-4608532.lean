import OMAStatements.S_mse_4608532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4608532.main := by
  intro a b c hc hcb hba
  have hb : 0 < b := by linarith
  have ha : 0 < a := by linarith
  have h1 : 0 < a - b := by linarith
  have h2 : 0 < b - c := by linarith
  nlinarith [mul_pos (mul_pos h1 h2) (mul_pos ha hb), mul_pos (mul_pos h1 h2) (mul_pos hb hc),
    mul_pos (mul_pos h1 h2) (mul_pos ha hc), mul_pos (mul_pos h1 h1) (mul_pos ha hb),
    mul_pos (mul_pos h2 h2) (mul_pos hb hc), mul_pos (mul_pos h1 h1) (mul_pos ha hc),
    mul_pos (mul_pos h2 h2) (mul_pos ha hc), mul_pos (mul_pos h1 h2) (mul_pos hc hc),
    mul_pos (mul_pos h1 h1) (mul_pos hb hc), mul_pos (mul_pos h2 h2) (mul_pos ha hb)]
