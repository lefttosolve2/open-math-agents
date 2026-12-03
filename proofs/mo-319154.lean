import OMAStatements.S_mo_319154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hD : 0 < C * A + B + 1 := by linarith
  have he0 : 0 < B / (C * A + B + 1) := div_pos hB hD
  have he1 : B / (C * A + B + 1) < 1 := by
    rw [div_lt_one hD]
    linarith
  have h1 : C * A * (B / (C * A + B + 1)) < B := by
    rw [mul_div_assoc', div_lt_iff₀ hD]
    nlinarith
  refine ⟨B / (C * A + B + 1), he0, ?_⟩
  have h2 : (B / (C * A + B + 1)) ^ 2 ≤ B / (C * A + B + 1) := by nlinarith
  have h3 : C * A * (B / (C * A + B + 1)) ^ 2 ≤ C * A * (B / (C * A + B + 1)) :=
    mul_le_mul_of_nonneg_left h2 hCA
  have h4 : C * A * (B / (C * A + B + 1)) ^ 4 =
      (C * A * (B / (C * A + B + 1)) ^ 2) * (B / (C * A + B + 1)) ^ 2 := by ring
  rw [h4]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    (mul_lt_mul_of_pos_right h1 (by positivity))
