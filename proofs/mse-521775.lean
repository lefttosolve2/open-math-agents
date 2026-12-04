import OMAStatements.S_mse_521775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_521775.main := by
  rintro x ⟨q, hq⟩ ⟨r, hr⟩
  have hpos : (0 : ℝ) < (q : ℝ) * (2 * (q : ℝ) + (r : ℝ)) + 4 := by
    rw [← hq, ← hr]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 3), sq_nonneg (x ^ 4)]
  refine ⟨(2 * q + 2 * r + q ^ 3) / (q * (2 * q + r) + 4), ?_⟩
  push_cast
  rw [eq_div_iff hpos.ne', ← hq, ← hr]
  ring
