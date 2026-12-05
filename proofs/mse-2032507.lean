import OMAStatements.S_mse_2032507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2032507.main := by
  intro a ha
  have h : 0 ≤ (a ^ 10 - 1) * (a - 1) := by
    rcases le_total a 1 with h | h
    · have h1 : a ^ 10 ≤ 1 := pow_le_one₀ ha.le h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h1 : 1 ≤ a ^ 10 := one_le_pow₀ h
      exact mul_nonneg (by linarith) (by linarith)
  have e : 1 / a + a ^ 10 - (1 + a ^ 9) = (a ^ 10 - 1) * (a - 1) / a := by
    field_simp
    ring
  have h2 : 0 ≤ (a ^ 10 - 1) * (a - 1) / a := div_nonneg h ha.le
  linarith
