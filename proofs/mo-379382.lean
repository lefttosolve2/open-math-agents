import OMAStatements.S_mo_379382
import Mathlib

-- Problem: Quadrics tangent to lines
-- Upstream: formal-conjectures statements/mo-379382.lean:0 (declaration OMA.S_mo_379382.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4 * a) * h1 + (2 * a * r + b) * h2
  · intro h
    set r := -b / (2 * a) with hr_def
    have hr : 2 * a * r = -b := by
      rw [hr_def]
      field_simp
    refine ⟨r, ?_, by linear_combination hr⟩
    have h4 : (4 * a) * (a * r ^ 2 + b * r + c) = 0 := by
      linear_combination (2 * a * r + b) * hr - h
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) ha)

