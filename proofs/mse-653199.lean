import OMAStatements.S_mse_653199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_653199.main := by
  intro x
  rw [← sq_lt_sq]
  have hq : 0 < x ^ 2 - 2 * x + 4 := by nlinarith [sq_nonneg (x - 1)]
  have e : (x ^ 2 - 3 * x + 2) ^ 2 - (x + 2) ^ 2 = x * (x - 4) * (x ^ 2 - 2 * x + 4) := by ring
  constructor
  · intro h
    have h2 : x * (x - 4) * (x ^ 2 - 2 * x + 4) < 0 := by linarith
    have h3 : x * (x - 4) < 0 := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_nonneg hc hq.le]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have h3 : x * (x - 4) < 0 := by nlinarith
    nlinarith [mul_neg_of_neg_of_pos h3 hq]
