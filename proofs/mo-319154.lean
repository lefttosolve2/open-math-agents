import OMAStatements.S_mo_319154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hD : 0 < C * A + B := by linarith
  have he0 : 0 < B / (C * A + B) := div_pos hB hD
  have he1 : B / (C * A + B) ≤ 1 := by
    rw [div_le_one hD]
    linarith
  have key : C * A * (B / (C * A + B)) < B := by
    rw [mul_div_assoc', div_lt_iff₀ hD]
    nlinarith
  refine ⟨B / (C * A + B), he0, ?_⟩
  have h2 : C * A * (B / (C * A + B)) ^ 2 < B := by
    have h3 : C * A * (B / (C * A + B)) ^ 2 ≤ C * A * (B / (C * A + B)) := by
      have h4 : (B / (C * A + B)) ^ 2 ≤ B / (C * A + B) := by nlinarith
      exact mul_le_mul_of_nonneg_left h4 hCA
    linarith
  have h5 := mul_lt_mul_of_pos_right h2 (pow_pos he0 2)
  calc C * A * (B / (C * A + B)) ^ 4
      = C * A * (B / (C * A + B)) ^ 2 * (B / (C * A + B)) ^ 2 := by ring
    _ < B * (B / (C * A + B)) ^ 2 := h5
