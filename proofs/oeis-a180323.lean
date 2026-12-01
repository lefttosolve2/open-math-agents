import OMAStatements.S_oeis_a180323

-- Problem: A180323: Positive numbers l of the form l = A007913(k^4 - 4*k*m^3), where 1 <= k <= 5*l, 1 <= |m| <= 5*l.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a180323.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a180323

theorem OMA.solution : type_of% @OMA.S_oeis_a180323.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
