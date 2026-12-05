import OMAStatements.S_mse_2893478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2893478.main := by
  intro x y hx0 hx1 hy0 hy1
  by_contra h
  push_neg at h
  rw [max_lt_iff, max_lt_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hp1 : x * y > 1 / 9 := by nlinarith
  have hs : x + y < 4 / 9 + 2 * (x * y) := by nlinarith
  have hb : 0 < 4 / 9 + 2 * (x * y) + (x + y) := by nlinarith [mul_nonneg hx0 hy0]
  have hsq : (x + y) ^ 2 < (4 / 9 + 2 * (x * y)) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hs) hb]
  nlinarith [hsq, sq_nonneg (x - y), mul_pos (sub_pos.2 hp1) (sub_pos.2 h2)]
