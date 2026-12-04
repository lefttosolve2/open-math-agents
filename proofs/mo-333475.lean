import OMAStatements.S_mo_333475

-- Problem: mo-333475
-- Upstream: formal-conjectures statements/mo-333475.lean (declaration OMA.S_mo_333475.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A nonzero second coefficient would express the square root of two as a rational quotient. The remaining coefficient then vanishes.
-/

-- Agent: codex
-- Model: gpt-6.2

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b hab
  have hb : b = 0 := by
    by_contra h
    have hreal : (b : ℝ) ≠ 0 := by exact_mod_cast h
    apply irrational_sqrt_two.ne_rat (-a / b)
    push_cast
    apply (eq_div_iff hreal).mpr
    rw [mul_comm]
    linear_combination hab
  subst b
  refine ⟨?_, rfl⟩
  exact_mod_cast (show (a : ℝ) = 0 by simpa using hab)
