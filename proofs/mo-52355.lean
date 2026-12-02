import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  have hq2 : q ^ 2 ≠ 1 := by
    intro h
    have : (q - 1) * (q + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have hpos : 0 < 1 - q ^ 2 + q ^ 4 := by nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]
  have hq6 : q ^ 12 ≠ 1 := by
    intro h
    have : (q ^ 2 - 1) * ((q ^ 2 + 1) * (q ^ 4 + q ^ 2 + 1) * (1 - q ^ 2 + q ^ 4)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hq2 (by linarith)
    · have : 0 < (q ^ 2 + 1) * (q ^ 4 + q ^ 2 + 1) * (1 - q ^ 2 + q ^ 4) := by positivity
      linarith
  unfold qint
  have e1 : q - q⁻¹ ≠ 0 := by
    intro h; apply hq2; field_simp at h; linear_combination h
  have e6 : q ^ 6 - (q ^ 6)⁻¹ ≠ 0 := by
    intro h; apply hq6; field_simp at h; linear_combination h
  field_simp
  ring
