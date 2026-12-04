import OMAStatements.S_mo_319154
import Mathlib

-- Problem: mo-319154, for small e > 0 the quartic term C A e^4 is below B e^2
-- Upstream: formal-conjectures statements/mo-319154.lean:0 (declaration OMA.S_mo_319154.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: e = B / (C A + 1 + B) lies in (0, 1) and satisfies C A e < B.

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hD0 : 0 ≤ C * A := mul_nonneg hC hA.le
  have hden : 0 < C * A + 1 + B := by linarith
  have he0 : 0 < B / (C * A + 1 + B) := div_pos hB hden
  have he1 : B / (C * A + 1 + B) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hDe : C * A * (B / (C * A + 1 + B)) < B := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [mul_pos hB hB]
  refine ⟨B / (C * A + 1 + B), he0, ?_⟩
  generalize B / (C * A + 1 + B) = e at he0 he1 hDe
  have hDe2 : C * A * e ^ 2 < B := by
    nlinarith [mul_nonneg (mul_nonneg hD0 he0.le) (sub_nonneg.mpr he1.le)]
  have h : C * A * e ^ 4 = (C * A * e ^ 2) * e ^ 2 := by ring
  rw [h]
  exact mul_lt_mul_of_pos_right hDe2 (by positivity)
