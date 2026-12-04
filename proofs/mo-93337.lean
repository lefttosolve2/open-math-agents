import OMAStatements.S_mo_93337
import Mathlib

-- Problem: mo-93337, over the reals ab = cd and ad + bc = 0 imply ad - bc = 0
-- Upstream: formal-conjectures statements/mo-93337.lean:0 (declaration OMA.S_mo_93337.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: (ad - bc)^2 + 4 (ab)^2 = (ad + bc)^2 + 4ab(ab - cd) = 0, a sum of two squares.

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have h : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 = 0 := by
    linear_combination (a * d + b * c) * h2 + 4 * a * b * h1
  have h3 : (a * d - b * c) ^ 2 = 0 := by nlinarith [sq_nonneg (a * b), sq_nonneg (a * d - b * c)]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
