import OMAStatements.S_mse_2843802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2843802.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  have h1 := abs_nonneg (2 * x - 3)
  have h2 := abs_nonneg (x + 3)
  by_contra h
  push_neg at h
  have e1 : |2 * x - 3| = 0 := by linarith
  have e2 : |x + 3| = 0 := by linarith
  rw [abs_eq_zero] at e1 e2
  linarith
