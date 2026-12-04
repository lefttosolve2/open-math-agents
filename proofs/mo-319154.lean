import OMAStatements.S_mo_319154
import Mathlib

/- Take `e = B / (C * A + B)`, which lies in `(0, 1]`; then `C * A * e ^ 2 ≤ C * A * e < B`. -/
theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hD : 0 ≤ C * A := mul_nonneg hC hA.le
  have hpos : 0 < C * A + B := by linarith
  have he0 : 0 < B / (C * A + B) := div_pos hB hpos
  have he1 : B / (C * A + B) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have h3 : C * A * (B / (C * A + B)) < B := by
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    nlinarith [mul_pos hB hB]
  generalize B / (C * A + B) = e at he0 he1 h3
  refine ⟨e, he0, ?_⟩
  have h2 : e ^ 2 ≤ e := by nlinarith
  have h5 : 0 < e ^ 2 := by positivity
  have h4 : C * A * e ^ 2 < B := by nlinarith [mul_le_mul_of_nonneg_left h2 hD]
  nlinarith [mul_lt_mul_of_pos_right h4 h5]
