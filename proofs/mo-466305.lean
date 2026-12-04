import OMAStatements.S_mo_466305

-- Problem: mo-466305
-- Upstream: formal-conjectures statements/mo-466305.lean (declaration OMA.S_mo_466305.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Evaluate the equality at zero, one, and minus one to recover the three coefficients. Recombine the coefficient equalities for the reverse direction.
-/

-- Agent: codex
-- Model: gpt-6.2

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have hzero := h 0
    have hpos := h 1
    have hneg := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * hpos + (1 / 2 : ℂ) * hneg - hzero
    · linear_combination (1 / 2 : ℂ) * hneg - (1 / 2 : ℂ) * hpos
    · linear_combination hzero
  · rintro ⟨hlead, hlinear, hconst⟩ t
    linear_combination t ^ 2 * hlead - t * hlinear + hconst
