import OMAStatements.S_mo_284420

-- Problem: mo-284420
-- Upstream: formal-conjectures statements/mo-284420.lean (declaration OMA.S_mo_284420.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The difference is c (y - y0)^2 with c y0 = -b x1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ ha hc hbc
  have hy0 : b * x₁ + c * (-b * x₁ / c) = 0 := by
    first | (field_simp; ring) | field_simp
  refine ⟨fun y => ?_, ?_⟩
  · have key : a*x₁^2+2*b*x₁*y+c*y^2 - (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2) = c*(y-(-b*x₁/c))^2 := by
      linear_combination (2 * (y - (-b * x₁ / c))) * hy0
    nlinarith [mul_nonneg hc.le (sq_nonneg (y - (-b*x₁/c)))]
  · rw [show -b*x₂/c - (-b*x₁/c) = -(b/c) * (x₂ - x₁) by ring, abs_mul, abs_neg]
