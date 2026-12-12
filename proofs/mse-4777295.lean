import OMAStatements.S_mse_4777295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4777295.main := by
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun x hx => ?_⟩
  have h1 : |x - 2| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 2| < ε := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨hl, hr⟩ := abs_lt.1 h1
  have hx1 : 0 < x + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have e : 3 / (x + 1) - 1 = (2 - x) / (x + 1) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hx1, div_lt_iff₀ hx1, abs_sub_comm]
  nlinarith [mul_pos hε hx0]
