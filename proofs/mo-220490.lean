import OMAStatements.S_mo_220490

-- Problem: mo-220490
-- Upstream: formal-conjectures statements/mo-220490.lean (declaration OMA.S_mo_220490.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand (P+Q)^2 = P+Q+(PQ+QP) using idempotence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have e : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]; abel
  rw [e]
  constructor
  · intro h; simpa using h
  · intro h; rw [h, add_zero]
