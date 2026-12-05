import OMAStatements.S_mo_239685

-- Problem: mo-239685
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hz hβ x y z
  have e : ∀ a b c : R, h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ, mul_sub, ← mul_assoc, ← mul_assoc, hc c, mul_assoc c h, hβ]
  apply hz
  apply hz
  simp only [mul_add]
  rw [e, e, e]
  noncomm_ring
