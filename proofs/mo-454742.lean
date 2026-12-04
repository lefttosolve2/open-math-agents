import OMAStatements.S_mo_454742
import Mathlib

-- Subtracting the two quadratics gives (a - c) * x + (b - d) = 0 and the same for y,
-- so (a - c) * (x - y) = 0.

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac h1 h2 h3 h4
  have h : (a - c) * (x - y) = 0 := by
    linear_combination h1 - h2 - h3 + h4
  rcases mul_eq_zero.mp h with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) hac
  · exact sub_eq_zero.mp h5
