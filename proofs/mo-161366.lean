import OMAStatements.S_mo_161366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161366.main := by
  intro a b c h
  refine ⟨-(b - 2 * c) / (2 * (a - b + c)), fun x => ?_⟩
  have hne : a - b + c ≠ 0 := h.ne'
  have key : a * x ^ 2 + b * x * (1 - x) + c * (1 - x) ^ 2
      - (a * (-(b - 2 * c) / (2 * (a - b + c))) ^ 2
        + b * (-(b - 2 * c) / (2 * (a - b + c))) * (1 - -(b - 2 * c) / (2 * (a - b + c)))
        + c * (1 - -(b - 2 * c) / (2 * (a - b + c))) ^ 2)
      = (a - b + c) * (x - -(b - 2 * c) / (2 * (a - b + c))) ^ 2 := by
    field_simp
    ring
  have := mul_nonneg h.le (sq_nonneg (x - -(b - 2 * c) / (2 * (a - b + c))))
  linarith
