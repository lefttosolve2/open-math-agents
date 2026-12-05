import OMAStatements.S_mo_212259

-- Problem: mo-212259
-- Upstream: formal-conjectures statements/mo-212259.lean (declaration OMA.S_mo_212259.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x^2 - y^2 = (x - y)(x + y); the integrand is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  exact ⟨fun x y h => by rw [div_eq_iff (sub_ne_zero.mpr h)]; ring, by simp⟩
