import OMAStatements.S_mo_429496
import Mathlib

-- Problem: mo-429496, the minimizers of |x| + |x - 1| are exactly the points of [0, 1]
-- Upstream: formal-conjectures statements/mo-429496.lean:0 (declaration OMA.S_mo_429496.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 : |x| + |x - 1| ≤ 1 := by simpa using h 0
    rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (x - 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩ z
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases abs_cases z with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (z - 1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
